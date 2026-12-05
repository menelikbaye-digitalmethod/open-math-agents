import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R2.H1.R1
-- Eliminates the core-fed binary fork case (n | prod_{p | c} (1 + p^e(p))) with explicit bound
-- K = 1 + prod_{p | c} (1 + p^e(p)), proves (∃ l ∈ T, n | 1 + l), 2 | k, and k | 2 * b,
-- and splits into k = 2 (n % 4 = 1, k.Coprime c), k = 2^s with s >= 2 (n % 4 = 3, k.Coprime c),
-- and ∃ p ∈ c.primeFactors, p | k.

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ l ∈ c.primeFactors, 2 ≤ c.factorization l) →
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
      n % 4 = 1 → k.Coprime c → k = 2 → n + 1 = 2 * P →
      P ≤ K*(v/k-P)

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ l ∈ c.primeFactors, 2 ≤ c.factorization l) →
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
      n % 4 = 3 → k.Coprime c → 4 ∣ k → (∃ s : ℕ, 2 ≤ s ∧ k = 2 ^ s) →
      P ≤ K*(v/k-P)

def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ l ∈ c.primeFactors, 2 ≤ c.factorization l) →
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
      (∃ p ∈ c.primeFactors, p ∣ k) →
      P ≤ K*(v/k-P)

theorem u_split {a c : ℕ} (ha : 1 ≤ a) (hc : Odd c) :
    ∏ l ∈ (2 ^ a * c).primeFactors, (1 + l ^ (2 ^ a * c).factorization l) =
      (1 + 2 ^ a) * ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have h2a0 : 2 ^ a ≠ 0 := pow_ne_zero _ (by norm_num)
  have hcop : Nat.Coprime (2 ^ a) c := (Nat.coprime_two_left.mpr hc).pow_left a
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [hcop.primeFactors_mul, Nat.primeFactors_pow 2 (by omega), Nat.Prime.primeFactors Nat.prime_two]
    simp
  have h2not : 2 ∉ c.primeFactors := fun h2 => by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mem_primeFactors h2
    obtain ⟨m, hm⟩ := hc
    omega
  rw [hpf, Finset.prod_insert h2not]
  have hf2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.coe_add, Pi.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (fun h => h2not (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hc0⟩)),
      add_zero]
  rw [hf2]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hp_dvd : p ∣ c := Nat.dvd_of_mem_primeFactors hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := fun he => by subst he; exact h2not hp
  have hnot : ¬ p ∣ 2 ^ a := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow h))
  have hfp : (2 ^ a * c).factorization p = c.factorization p := by
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot, zero_add]
  rw [hfp]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2.H1 := by
  intro h1 h2 h3 c hc hcf
  obtain ⟨K1, hK1⟩ := h1 c hc hcf
  obtain ⟨K2, hK2⟩ := h2 c hc hcf
  obtain ⟨K3, hK3⟩ := h3 c hc hcf
  set Uc := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  refine ⟨max (1 + Uc) (max K1 (max K2 K3)), ?_⟩
  intro a T
  dsimp only
  intro ha hnp hnd hkcop hW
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
  have h2b : 2 ∣ b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hnod : n % 2 = 1 := by
    have hnb : ¬ n ∣ b := (hWp n hnW).2
    have hn2 : n ≠ 2 := fun h => hnb (h ▸ h2b)
    exact Nat.odd_iff.mp (hnp.odd_of_ne_two hn2)
  have hxodd : x % 2 = 1 := by
    have hxp : x.Prime := (hWp x hxW).1
    have hxb : ¬ x ∣ b := (hWp x hxW).2
    have hx2 : x ≠ 2 := fun h => hxb (h ▸ h2b)
    exact Nat.odd_iff.mp (hxp.odd_of_ne_two hx2)
  have hyodd : y % 2 = 1 := by
    have hyp : y.Prime := (hWp y hyW).1
    have hyb : ¬ y ∣ b := (hWp y hyW).2
    have hy2 : y ≠ 2 := fun h => hyb (h ▸ h2b)
    exact Nat.odd_iff.mp (hyp.odd_of_ne_two hy2)
  have h2k : 2 ∣ k := by
    apply Nat.dvd_gcd
    · omega
    · rw [hvden]
      have h2x : 2 ∣ 1 + x := by omega
      exact (h2x.trans (dvd_mul_right _ _)).trans (dvd_mul_left _ _)
  have hk_pos : 0 < k := Nat.gcd_pos_of_pos_left v (Nat.succ_pos n)
  have hk_dvd_2b : k ∣ 2 * b := by
    have hkB : k ∣ 2 * b * m := (Nat.gcd_dvd_right (n + 1) v).trans hv_dvd_B
    exact hkcop.dvd_of_dvd_mul_right hkB
  have hvkP : 1 ≤ v / k - P := by
    rw [hvden, Nat.mul_div_cancel_left _ hk_pos, hPxy]
    have hx0 : 1 ≤ x := (hWp x hxW).1.pos
    have hy0 : 1 ≤ y := (hWp y hyW).1.pos
    rw [show (1 + x) * (1 + y) = 1 + x + y + x * y by ring]
    omega
  by_cases hT_src : ∃ l ∈ T, n ∣ 1 + l
  · by_cases hcop_c : k.Coprime c
    · have hk_pow2a : k ∣ 2 ^ (a + 1) := by
        have h1 : k ∣ 2 ^ (a + 1) * c := by
          have : 2 * b = 2 ^ (a + 1) * c := by rw [pow_succ']; exact (mul_assoc 2 (2 ^ a) c).symm
          rwa [← this]
        exact hcop_c.dvd_of_dvd_mul_right h1
      by_cases hn4 : n % 4 = 1
      · have hk2eq : k = 2 := by
          have hk_n1 : k ∣ n + 1 := Nat.gcd_dvd_left (n + 1) v
          have h4n1 : ¬ 4 ∣ n + 1 := by omega
          have hk4 : ¬ 4 ∣ k := fun h => h4n1 (h.trans hk_n1)
          obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hk_pow2a
          rcases s with _ | _ | s
          · rw [hs, pow_zero] at h2k; omega
          · rw [hs, pow_one]
          · exfalso; apply hk4; rw [hs]; exact ⟨2 ^ s, by ring⟩
        have hn1eq : n + 1 = 2 * P := by
          have := Nat.div_mul_cancel (Nat.gcd_dvd_left (n + 1) v)
          change P * k = n + 1 at this
          rw [hk2eq] at this
          linarith
        exact (hK1 a T ha hnp hnd hkcop ⟨hxy, hxn, hyn, hxT, hyT, hnT, hPxy, hvden, hW4, hWI, hWp⟩
          hT_src h2k hk_dvd_2b hn4 hcop_c hk2eq hn1eq).trans
          (Nat.mul_le_mul_right _ (by omega))
      · have hn4_3 : n % 4 = 3 := by omega
        have hk4 : 4 ∣ k := by
          have hk_n1 : k ∣ n + 1 := Nat.gcd_dvd_left (n + 1) v
          have h4n1 : 4 ∣ n + 1 := by omega
          have hkP : k * P = n + 1 := by
            rw [mul_comm]; exact Nat.div_mul_cancel hk_n1
          have hPodd : P % 2 = 1 := by rw [hPxy, Nat.mul_mod, hxodd, hyodd]
          have h4kP : 4 ∣ k * P := hkP ▸ h4n1
          have hcop4P : Nat.Coprime 4 P := by
            have h2P : Nat.Coprime 2 P := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hPodd)
            simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2P.pow_left 2
          exact hcop4P.dvd_of_dvd_mul_right h4kP
        have hk2s : ∃ s : ℕ, 2 ≤ s ∧ k = 2 ^ s := by
          obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hk_pow2a
          refine ⟨s, ?_, hs⟩
          by_contra hs2
          have : s = 0 ∨ s = 1 := by omega
          rcases this with rfl | rfl <;> rw [hs] at hk4 <;> omega
        exact (hK2 a T ha hnp hnd hkcop ⟨hxy, hxn, hyn, hxT, hyT, hnT, hPxy, hvden, hW4, hWI, hWp⟩
          hT_src h2k hk_dvd_2b hn4_3 hcop_c hk4 hk2s).trans
          (Nat.mul_le_mul_right _ (by omega))
    · have hpk : ∃ p ∈ c.primeFactors, p ∣ k := by
        have hgcd_ne1 : k.gcd c ≠ 1 := hcop_c
        set p := (k.gcd c).minFac
        have hpp : p.Prime := Nat.minFac_prime hgcd_ne1
        have hpd : p ∣ k.gcd c := Nat.minFac_dvd _
        exact ⟨p, Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans (Nat.gcd_dvd_right k c), hc0⟩,
          hpd.trans (Nat.gcd_dvd_left k c)⟩
      exact (hK3 a T ha hnp hnd hkcop ⟨hxy, hxn, hyn, hxT, hyT, hnT, hPxy, hvden, hW4, hWI, hWp⟩
        hT_src h2k hk_dvd_2b hpk).trans
        (Nat.mul_le_mul_right _ (by omega))
  · have hnu : n ∣ u := by
      rcases hnp.dvd_mul.mp hn_dvd_A with h1 | h2'
      · exact h1
      · obtain ⟨l, hlT, hnl⟩ := (Prime.dvd_finsetProd_iff hnp.prime _).mp h2'
        exact absurd ⟨l, hlT, hnl⟩ hT_src
    have hu_eq : u = (1 + 2 ^ a) * Uc := u_split (by omega) hc
    rw [hu_eq] at hnu
    have hnUc : n ∣ Uc := by
      rcases hnp.dvd_mul.mp hnu with h2a | hUc
      · exact absurd (by rwa [Nat.add_comm] at h2a) hnd
      · exact hUc
    have hUc_pos : 0 < Uc := Finset.prod_pos fun p _ => Nat.add_pos_left Nat.one_pos _
    have hn_le : n ≤ Uc := Nat.le_of_dvd hUc_pos hnUc
    have hP_le : P ≤ 1 + Uc := by
      have : P ≤ n + 1 := Nat.div_le_self (n + 1) k
      omega
    calc P ≤ 1 + Uc := hP_le
      _ ≤ (1 + Uc) * (v / k - P) := Nat.le_mul_of_pos_right _ hvkP
      _ ≤ max (1 + Uc) (max K1 (max K2 K3)) * (v / k - P) :=
          Nat.mul_le_mul_right _ (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H1_R1
