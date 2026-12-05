import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3

/-!
# Binary-seed supplier paths above a fixed odd core
A prime above the fixed core divisor sum has a strictly increasing supplier
chain ending in a divisor of the binary seed. We use the unique-supplier
theorem of @Carson1903's parent reduction. All multipliers are even, and
their two-adic valuations charge distinct vertices of the simple support.

If the chain begins at 2^k-1, its terminal is 2^k M-C, where M is the
product of the edge multipliers and 1 ≤ C < 2M. Comparing its divisibility
of 2^a+1 with this identity shows that a+1 ≥ 2k + v₂(M). This also
gives a+1 ≥ 2k + the length of the path. The remaining bounds concern
a direct binary-seed supplier and a path with at least two edges.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3_H1_R1.Chains

theorem follow_pos {p : ℕ} (hp : 0 < p) {ms : List ℕ}
    (hm : ∀ m ∈ ms, 2 ≤ m) : 0 < (ms.foldr (fun m v : ℕ => m*v-1) p) := by
  induction ms with
  | nil => exact hp
  | cons m ms ih =>
    have h1 := hm m (.head _)
    have h2 := ih (fun n hn => hm n (.tail _ hn))
    have := Nat.mul_le_mul h1 (Nat.succ_le_of_lt h2)
    change 0 < m * (ms.foldr (fun m v : ℕ => m*v-1) p) - 1
    omega

theorem telescope {p : ℕ} (hp : 0 < p) {ms : List ℕ}
    (hm : ∀ m ∈ ms, 2 ≤ m) :
    (ms.foldr (fun m v : ℕ => m*v-1) p) + (ms.foldr (fun m v : ℕ => m*v+1) 1) = ms.prod * (p + 1) := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    have ht := fun n (hn : n ∈ ms) => hm n (.tail _ hn)
    have h1 := hm m (.head _)
    have h2 := follow_pos hp ht
    have h3 := Nat.mul_pos (show 0 < m by omega) h2
    change m * (ms.foldr (fun m v : ℕ => m*v-1) p) - 1 + (m * (ms.foldr (fun m v : ℕ => m*v+1) 1) + 1) = (m * ms.prod) * (p+1)
    calc
      _ = m * ((ms.foldr (fun m v : ℕ => m*v-1) p) + (ms.foldr (fun m v : ℕ => m*v+1) 1)) := by rw [Nat.mul_add]; omega
      _ = _ := by rw [ih ht, Nat.mul_assoc]

theorem loss_lt {ms : List ℕ} (hm : ∀ m ∈ ms, 2 ≤ m) : (ms.foldr (fun m v : ℕ => m*v+1) 1) < 2 * ms.prod := by
  induction ms with
  | nil => decide
  | cons m ms ih =>
    have h1 := hm m (.head _)
    have h2 := ih (fun n hn => hm n (.tail _ hn))
    have h := Nat.mul_le_mul_left m (Nat.succ_le_of_lt h2)
    change m * (ms.foldr (fun m v : ℕ => m*v+1) 1) + 1 < 2 * (m * ms.prod)
    nlinarith only [h1, h]

/-- A chain ending at a divisor of the binary seed leaves at least k-1
powers of two beyond the Mersenne exponent and the chain's own two-adic cost. -/
theorem seed_chain_bound {k a b : ℕ} {ms : List ℕ} (hk : 3 ≤ k)
    (hm : ∀ m ∈ ms, 2 ≤ m) (hb : 2^b ∣ ms.prod) (hcost : k+b ≤ a)
    (hseed : (ms.foldr (fun m v : ℕ => m*v-1) (2^k - 1)) ∣ 2^a + 1) :
    2*k + b - 1 ≤ a := by
  let t := a - (k+b)
  have ha : a = k + b + t := by dsimp [t]; omega
  have hone : 1 < (2:ℕ)^k := Nat.one_lt_pow (by omega) (by decide)
  let q := (ms.foldr (fun m v : ℕ => m*v-1) (2^k-1))
  obtain ⟨N, hN⟩ := hb
  have hs := telescope (p:=2^k-1) (by omega) hm
  change q + (ms.foldr (fun m v : ℕ => m*v+1) 1) = _ at hs
  rw [Nat.sub_add_cancel (by omega : 1 ≤ (2:ℕ)^k)] at hs
  have ident : N*(2^a+1) = q * 2^t + ((ms.foldr (fun m v : ℕ => m*v+1) 1) * 2^t + N) := by
    calc
      _ = (ms.prod * 2^k) * 2^t + N := by rw [ha, hN, pow_add, pow_add]; ring
      _ = _ := by rw [← hs]; ring
  have div : q ∣ (ms.foldr (fun m v : ℕ => m*v+1) 1) * 2^t + N := by
    have h : q ∣ N*(2^a+1) := dvd_mul_of_dvd_right hseed N
    rw [ident] at h
    exact (Nat.dvd_add_right (dvd_mul_right q (2^t))).mp h
  have hlt := loss_lt hm
  have ml : 0 < ms.prod := by omega
  have npos : 0 < N := by
    by_contra! h
    have he : N = 0 := by omega
    rw [he, Nat.mul_zero] at hN
    omega
  have nle : N ≤ ms.prod := by rw [hN]; exact Nat.le_mul_of_pos_left N (by positivity)
  have le := Nat.le_of_dvd (show 0 < (ms.foldr (fun m v : ℕ => m*v+1) 1) * 2^t + N by omega) div
  by_contra! hbad
  have hsmall : t+2 ≤ k := by omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hsmall
  rw [pow_add] at hpow
  have hfour : (2:ℕ)^2 = 4 := by decide
  rw [hfour] at hpow
  have h_big := Nat.mul_le_mul_left ms.prod hpow
  have h_loss := Nat.mul_lt_mul_of_pos_right hlt (show 0 < (2:ℕ)^t by positivity)
  have small_prod : 2 * ms.prod + (2 * ms.prod * 2^t + ms.prod) < ms.prod * 2^k := by
    have hkpow : 8 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have hf := Nat.mul_le_mul_left ms.prod hkpow
    nlinarith only [hf, h_big, ml]
  omega

theorem weight_dvd {ms : List ℕ} (hm : ∀ m ∈ ms, 2 ≤ m) : 2 ^ (ms.map (fun m : ℕ => m.factorization 2)).sum ∣ ms.prod := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    have hmp := hm m (.head _)
    have hpow : (2 : ℕ) ^ m.factorization 2 ∣ m :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr le_rfl
    change 2 ^ (m.factorization 2 + (ms.map (fun m : ℕ => m.factorization 2)).sum) ∣ m * ms.prod
    rw [pow_add]
    exact Nat.mul_dvd_mul hpow (ih (fun n hn => hm n (.tail _ hn)))

theorem weighted_seed_chain_bound {k a : ℕ} {ms : List ℕ} (hk : 3 ≤ k)
    (hm : ∀ m ∈ ms, 2 ≤ m) (hseed : (ms.foldr (fun m v : ℕ => m*v-1) (2^k - 1)) ∣ 2^a + 1) :
    2*k + (ms.map (fun m : ℕ => m.factorization 2)).sum - 1 ≤ a := by
  apply seed_chain_bound hk hm (weight_dvd hm) _ hseed
  let q := (ms.foldr (fun m v : ℕ => m*v-1) (2^k-1))
  have hone : 1 < (2:ℕ)^k := Nat.one_lt_pow (by omega) (by decide)
  have hs := telescope (p:=2^k-1) (by omega) hm
  change q + (ms.foldr (fun m v : ℕ => m*v+1) 1) = _ at hs
  rw [Nat.sub_add_cancel (by omega : 1 ≤ (2:ℕ)^k)] at hs
  have hlt := loss_lt hm
  have ml : 0 < ms.prod := by omega
  have powle := Nat.le_of_dvd ml (weight_dvd hm)
  have qle : q ≤ 2^a + 1 := Nat.le_of_dvd (Nat.succ_pos (2^a)) hseed
  by_contra! hcost
  have hh : a+1 ≤ k + (ms.map (fun m : ℕ => m.factorization 2)).sum := by omega
  have h_half := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  rw [pow_succ, pow_add] at h_half
  have doubleprod := Nat.mul_le_mul_left ((2:ℕ)^k) powle
  have hlarge : 8 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have big := Nat.mul_le_mul_left ms.prod hlarge
  nlinarith only [hs, hlt, ml, qle, h_half, doubleprod, big]

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3_H1_R1.Chains

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3_H1_R1.Chains

/-- A strictly increasing supplier path from a starting prime to the binary seed.
Its two-adic cost is charged to distinct vertices of the finite support. -/
theorem descend_to_seed_supported (P : ℕ → Prop) {p seed u : ℕ} {S : Finset ℕ}
    (hp : 2 ≤ p) (hpS : p ∈ S) (hS : ∀ x ∈ S, x ≤ u)
    (step : ∀ x ∈ S, p ≤ x → x ∣ seed ∨
      ∃ y ∈ S, ∃ m : ℕ, 2 ≤ m ∧ P m ∧ y = m * x - 1) :
    ∃ ms : List ℕ, (∀ m ∈ ms, 2 ≤ m ∧ P m) ∧ (∀ xs ∈ ms.tails, (xs.foldr (fun m v : ℕ => m*v-1) p) ∈ S) ∧ (ms.foldr (fun m v : ℕ => m*v-1) p) ∣ seed ∧
      (p+1).factorization 2 + (ms.map (fun m : ℕ => m.factorization 2)).sum ≤ ∑ x ∈ S, (x+1).factorization 2 := by
  let cost (x : ℕ) := (x+1).factorization 2
  have go (n : ℕ) : ∀ ms : List ℕ, ∀ T : Finset ℕ,
      (∀ m ∈ ms, 2 ≤ m ∧ P m) → (∀ xs ∈ ms.tails, (xs.foldr (fun m v : ℕ => m*v-1) p) ∈ S) → (ms.foldr (fun m v : ℕ => m*v-1) p) ∈ S → p ≤ (ms.foldr (fun m v : ℕ => m*v-1) p) →
      T ⊆ S → (∀ x ∈ T, x ≤ (ms.foldr (fun m v : ℕ => m*v-1) p)) →
      cost p + (ms.map (fun m : ℕ => m.factorization 2)).sum ≤ ∑ x ∈ T, cost x → u - (ms.foldr (fun m v : ℕ => m*v-1) p) ≤ n →
      ∃ mlist : List ℕ, (∀ m ∈ mlist, 2 ≤ m ∧ P m) ∧ (∀ xs ∈ mlist.tails, (xs.foldr (fun m v : ℕ => m*v-1) p) ∈ S) ∧ (mlist.foldr (fun m v : ℕ => m*v-1) p) ∣ seed ∧
        cost p + (mlist.map (fun m : ℕ => m.factorization 2)).sum ≤ ∑ x ∈ S, cost x := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro ms T hms hsupp hx hpx hT hmax hcost hn
      rcases step _ hx hpx with hseed | ⟨y,hy,m,hm,hmP,hyx⟩
      · exact ⟨ms,hms,hsupp,hseed,hcost.trans (Finset.sum_le_sum_of_subset hT)⟩
      · have hx2 : 2 ≤ (ms.foldr (fun m v : ℕ => m*v-1) p) := hp.trans hpx
        have hprod := Nat.mul_le_mul_right ((ms.foldr (fun m v : ℕ => m*v-1) p)) hm
        have hxy : (ms.foldr (fun m v : ℕ => m*v-1) p) < y := by omega
        have hy1 : y+1 = m * (ms.foldr (fun m v : ℕ => m*v-1) p) := by omega
        have hval : m.factorization 2 ≤ cost y := by
          change m.factorization 2 ≤ (y+1).factorization 2
          exact (Nat.factorization_le_iff_dvd (by omega : m ≠ 0) (by omega : y+1 ≠ 0)).2
            (hy1 ▸ dvd_mul_right m ((ms.foldr (fun m v : ℕ => m*v-1) p))) 2
        have hnew : ((m :: ms).foldr (fun m v : ℕ => m*v-1) p) = y := hyx.symm
        have hyT : y ∉ T := fun h => (not_lt_of_ge (hmax y h)) hxy
        have hyu := hS y hy
        refine ih (u-y) (by omega) (m::ms) (insert y T) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · simpa [hm, hmP] using hms
        · intro xs hxs
          rw [List.tails_cons, List.mem_cons] at hxs
          rcases hxs with rfl | ht
          · exact hnew ▸ hy
          · exact hsupp xs ht
        · simpa only [hnew] using hy
        · simpa only [hnew] using hpx.trans hxy.le
        · exact Finset.insert_subset hy hT
        · intro i hi
          rw [hnew]
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact le_rfl
          · exact (hmax i hi).trans hxy.le
        · rw [Finset.sum_insert hyT]
          change cost p + (m.factorization 2 + (ms.map (fun m : ℕ => m.factorization 2)).sum) ≤ cost y + ∑ x ∈ T, cost x
          omega
        · simp only [hnew, le_refl]
  exact go u [] {p} (by simp) (by simpa using hpS) hpS le_rfl (by simpa using hpS)
    (by simp) (by simp) (by omega)

/-- Each even multiplier costs at least one power of two. -/
theorem length_le_weight {ms : List ℕ} (hm : ∀ m ∈ ms, 2 ≤ m ∧ Even m) :
    ms.length ≤ (ms.map (fun m : ℕ => m.factorization 2)).sum := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨h2, he⟩ := hm m (.head _)
    have htail := ih (fun x hx => hm x (.tail _ hx))
    have hv := Nat.prime_two.factorization_pos_of_dvd (by omega : m ≠ 0) he.two_dvd
    change ms.length + 1 ≤ m.factorization 2 + (ms.map (fun m : ℕ => m.factorization 2)).sum
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3_H1_R1.Chains

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3_H1_R1.Chains

open OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3 (unique_shifted_parent)

/-- Every simple prime above the fixed odd-core divisor sum either divides the
binary seed or has an increasing simple supplier. -/
theorem balance_supplier_step {c a p : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hcore : (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < p)
    (hS : ∀ x ∈ S, x.Prime ∧ ¬ x ∣ 2^a*c)
    (hbal : (∏ q ∈ (2^a*c).primeFactors, (1 + q ^ (2^a*c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2*(2^a*c))*(∏ q ∈ S, q)) :
    ∀ x ∈ S, p ≤ x → x ∣ 2^a+1 ∨ ∃ y ∈ S, ∃ m : ℕ, 2 ≤ m ∧ y = m*x-1 := by
  intro x hx hpx
  by_cases seed : x ∣ 2^a+1
  · exact Or.inl seed
  have hpos : 0 < ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
    Finset.prod_pos fun _ _ => by omega
  have hnot : ¬ x ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    intro h
    exact (Nat.not_le_of_gt (hcore.trans_le hpx)) (Nat.le_of_dvd hpos h)
  obtain ⟨_, y, hy, hmin, hyx, _, _⟩ := unique_shifted_parent ha hc hx hS hbal seed hnot
  obtain ⟨m, hmul⟩ := hyx
  have x2 := (hS x hx).1.two_le
  refine Or.inr ⟨y, hy, m, ?_, ?_⟩
  · by_contra! h
    have := Nat.mul_le_mul_left x (show m ≤ 1 by omega)
    simp only [Nat.mul_one] at this
    omega
  · rw [Nat.mul_comm m x]
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3_H1_R1.Chains

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3_H1_R1.Chains

theorem balance_even_supplier_step {c a p : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hcore : (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < p)
    (hS : ∀ x ∈ S, x.Prime ∧ ¬ x ∣ 2^a*c)
    (hbal : (∏ q ∈ (2^a*c).primeFactors, (1 + q ^ (2^a*c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2*(2^a*c))*(∏ q ∈ S, q)) :
    ∀ x ∈ S, p ≤ x → x ∣ 2^a+1 ∨ ∃ y ∈ S, ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ y = m*x-1 := by
  intro x hx hpx
  rcases balance_supplier_step ha hc hcore hS hbal x hx hpx with hs | ⟨y, hy, m, hm, hmy⟩
  · exact Or.inl hs
  have ht : 2 ∣ 2^a*c := dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c
  have hodd (z : ℕ) (hz : z ∈ S) : Odd z :=
    (hS z hz).1.odd_of_ne_two (fun h => (hS z hz).2 (h ▸ ht))
  have hpos := Nat.mul_pos (show 0 < m by omega) (hS x hx).1.pos
  have hprod : m*x = y+1 := by omega
  obtain ⟨u,hu⟩ := hodd y hy
  have h2 : 2 ∣ m*x := ⟨u+1,by omega⟩
  have hme : 2 ∣ m := (Nat.prime_two.dvd_mul.mp h2).resolve_right (hodd x hx).not_two_dvd_nat
  exact Or.inr ⟨y,hy,m,hm,even_iff_two_dvd.mpr hme,hmy⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3_H1_R1.Chains

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3_H1_R1

open OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3_H1_R1.Chains

/-- The immediate supplier divides the binary seed. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    2 ≤ c.primeFactors.card → ∃ V : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ x ∈ S, x.Prime ∧ ¬ x ∣ b) →
      u * (∏ x ∈ S, (1+x)) = (2*b)*(∏ x ∈ S, x) →
      ∀ p ∈ S, ∀ (k : ℕ) (ms : List ℕ),
        (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < p →
        3 ≤ k → Odd k → 2^k = 1+p →
        ms.length = 1 →
        (∀ m ∈ ms, 2 ≤ m ∧ Even m) → (∀ xs ∈ ms.tails, (xs.foldr (fun m v : ℕ => m*v-1) p) ∈ S) →
        (ms.foldr (fun m v : ℕ => m*v-1) p) ∣ 2^a+1 →
        ms.length ≤ (ms.map (fun m : ℕ => m.factorization 2)).sum →
        k + (ms.map (fun m : ℕ => m.factorization 2)).sum ≤ ∑ x ∈ S, (x+1).factorization 2 →
        2*k + (ms.map (fun m : ℕ => m.factorization 2)).sum - 1 ≤ a → k ≤ V

/-- At least two supplier edges separate the Mersenne prime from the binary seed. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    2 ≤ c.primeFactors.card → ∃ V : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ x ∈ S, x.Prime ∧ ¬ x ∣ b) →
      u * (∏ x ∈ S, (1+x)) = (2*b)*(∏ x ∈ S, x) →
      ∀ p ∈ S, ∀ (k : ℕ) (ms : List ℕ),
        (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < p →
        3 ≤ k → Odd k → 2^k = 1+p →
        2 ≤ ms.length →
        (∀ m ∈ ms, 2 ≤ m ∧ Even m) → (∀ xs ∈ ms.tails, (xs.foldr (fun m v : ℕ => m*v-1) p) ∈ S) →
        (ms.foldr (fun m v : ℕ => m*v-1) p) ∣ 2^a+1 →
        ms.length ≤ (ms.map (fun m : ℕ => m.factorization 2)).sum →
        k + (ms.map (fun m : ℕ => m.factorization 2)).sum ≤ ∑ x ∈ S, (x+1).factorization 2 →
        2*k + (ms.map (fun m : ℕ => m.factorization 2)).sum - 1 ≤ a → k ≤ V

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3.H1 := by
  intro h₁ h₂ c hc hpow hcard
  obtain ⟨V₁, hV₁⟩ := h₁ c hc hpow hcard
  obtain ⟨V₂, hV₂⟩ := h₂ c hc hpow hcard
  let C := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  refine ⟨max C (max V₁ V₂), ?_⟩
  intro a S b u ha h4 hsub hS hbal p hp hk hodd _ hmer hnot _ _
  let k := (1+p).factorization 2
  by_cases hsmall : p ≤ C
  · have hlt : k < 2^k := Nat.lt_two_pow_self
    exact (show k ≤ C by change 2^k = 1+p at hmer; omega).trans (le_max_left _ _)
  have hcore : C < p := by omega
  have hxbound (x : ℕ) (hx : x ∈ S) : x ≤ u := (Finset.mem_Icc.mp (hsub hx)).2
  have step := balance_even_supplier_step (by omega : 0 < a) hc hcore hS hbal
  obtain ⟨ms, hm, hsupp, hseed, hcost⟩ :=
    descend_to_seed_supported Even (hS p hp).1.two_le hp hxbound step
  have hpform : 2^k-1 = p := by change 2^k = 1+p at hmer; omega
  have seeded : (ms.foldr (fun m v : ℕ => m*v-1) (2^k-1)) ∣ 2^a+1 := by simpa only [hpform] using hseed
  have hweight := weighted_seed_chain_bound hk (fun m h => (hm m h).1) seeded
  have hlen := length_le_weight hm
  have hd : ms ≠ [] := by rintro rfl; exact hnot hseed
  have hpos := List.length_pos_iff.mpr hd
  have hcost' : k + (ms.map (fun m : ℕ => m.factorization 2)).sum ≤ ∑ x ∈ S, (x+1).factorization 2 := by
    simpa only [k, Nat.add_comm 1 p] using hcost
  by_cases hone : ms.length = 1
  · exact (hV₁ a S ha h4 hsub hS hbal p hp k ms hcore hk hodd hmer hone hm hsupp hseed
      hlen hcost' hweight).trans ((le_max_left V₁ V₂).trans (le_max_right _ _))
  · exact (hV₂ a S ha h4 hsub hS hbal p hp k ms hcore hk hodd hmer (by omega) hm hsupp hseed
      hlen hcost' hweight).trans ((le_max_right V₁ V₂).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3_H1_R1
