import FormalConjectures.ErdosProblems.«647»

/-! An offset with a small cofactor and a short list of known prime factors can be
discharged without exact divisor counts. Repeated primes are allowed. The elementary
cofactor estimate is reused from the merged infinite-variant R1.H2 proof. -/
namespace OMA.R_Erdos647_erdos_647_R3
open ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ (u : ℕ) (L : List ℕ), (∀ p ∈ L, p.Prime) →
    (u * L.prod).divisors.card ≤ 2 ^ L.length * u.divisors.card

def H2 : Prop :=
  ∃ n : ℕ, 24 < n ∧ ∀ k : ℕ, 0 < k → k < n →
    (¬ ∃ (u : ℕ) (L : List ℕ), 0 < u ∧ (∀ p ∈ L, p.Prime) ∧
      n - k = u * L.prod ∧ 2 ^ L.length * (u + 2) ≤ 2 * (k + 2)) →
    σ 0 (n - k) ≤ k + 2

theorem two_mul_divisor_count_le {j : ℕ} (hj : 0 < j) :
    2 * j.divisors.card ≤ j + 2 := by
  have hsub : j.properDivisors ⊆ Finset.Icc 1 (j / 2) := by
    intro d hd
    refine Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_properDivisors hd, ?_⟩
    obtain ⟨k, hk, hjk⟩ := (Nat.mem_properDivisors_iff_exists hj.ne').mp hd
    have := Nat.mul_le_mul_left d (show 2 ≤ k from hk)
    omega
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  rw [← Nat.insert_self_properDivisors hj.ne', Finset.card_insert_of_notMem
    Nat.self_notMem_properDivisors]
  omega

theorem main : H1 → H2 → type_of% @Erdos647.erdos_647 := by
  classical
  intro hfactor
  rintro ⟨n, hn, remaining⟩
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨n, hn, ciSup_le ?_⟩
  intro j
  change (j : ℕ) + σ 0 (j : ℕ) ≤ n + 2
  by_cases hj : (j : ℕ) = 0
  · simp [hj]
  let k := n - (j : ℕ)
  have hjn := j.isLt
  have hk : 0 < k := Nat.sub_pos_of_lt hjn
  have hkn : k < n := by dsimp [k]; omega
  have hback : n - k = (j : ℕ) := by dsimp [k]; omega
  by_cases easy : ∃ (u : ℕ) (L : List ℕ), 0 < u ∧ (∀ p ∈ L, p.Prime) ∧
        n - k = u * L.prod ∧ 2 ^ L.length * (u + 2) ≤ 2 * (k + 2)
  · obtain ⟨u, L, hu, hprime, hprod, hcut⟩ := easy
    have hbase := Nat.mul_le_mul_left (2 ^ L.length) (two_mul_divisor_count_le hu)
    have hcount := hfactor u L hprime
    rw [hback] at hprod
    rw [ArithmeticFunction.sigma_zero_apply, hprod]
    have hc : 2 * (u * L.prod).divisors.card ≤ 2 * (k + 2) := calc
      _ ≤ 2 * (2 ^ L.length * u.divisors.card) := Nat.mul_le_mul_left 2 hcount
      _ = 2 ^ L.length * (2 * u.divisors.card) := by ring
      _ ≤ _ := hbase.trans hcut
    dsimp [k] at hc
    omega
  · have hs := remaining k hk hkn easy
    rw [hback] at hs
    dsimp [k] at hs
    omega

/- Necessary filters for the witness search. If d is a divisor below the
square root, the divisors of d and their multiples by m/d form two disjoint
subsets of the divisors of m. Small concrete divisors then rule out all but
one residue at each stage of a wheel. -/
theorem divisor_pair_lower {m d : ℕ} (dvd : d ∣ m) (large : d*d < m) :
    2*d.divisors.card ≤ m.divisors.card := by
  classical
  obtain ⟨q,rfl⟩ := dvd
  have hd : 0 < d := by
    by_contra! hz
    have he : d=0 := by omega
    simp [he] at large
  have hq : d < q := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul_left d h)) large
  have hqp : 0 < q := by omega
  let B := d.divisors.image (q*·)
  have dis : Disjoint d.divisors B := by
    rw [Finset.disjoint_left]
    intro x hx hb
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    have hu := Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hx)
    have h1 := Nat.pos_of_mem_divisors hy
    have hl : q ≤ q*y := by simpa using Nat.mul_le_mul_left q h1
    omega
  have hsub : d.divisors ∪ B ⊆ (d*q).divisors := by
    intro x hx
    refine Nat.mem_divisors.mpr ⟨?_,Nat.mul_ne_zero hd.ne' hqp.ne'⟩
    rcases Finset.mem_union.mp hx with h | h
    · exact (Nat.dvd_of_mem_divisors h).mul_right q
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      simpa only [Nat.mul_comm d q] using Nat.mul_dvd_mul_left q (Nat.dvd_of_mem_divisors hy)
  have bc : B.card=d.divisors.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hqp h)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint dis,bc] at hc
  omega

theorem wheel_residue_impossible {n W P j k d : ℕ} (large : 97368 < n)
    (pass : ∀ k : ℕ, 0 < k → k < n → (n-k).divisors.card ≤ k+2)
    (rep : ∃ b : ℕ, n=W*j+(W*P)*b) (small : d*d+k ≤ 97368)
    (hk : 0 < k) (before : k ≤ W*j) (period : d ∣ W*P)
    (offset : d ∣ W*j-k) (many : k+2 < 2*d.divisors.card) : False := by
  obtain ⟨b,rep⟩ := rep
  have hklt : k < n := by omega
  have eqn : n-k=(W*j-k)+(W*P)*b := by omega
  have dvd : d ∣ n-k := eqn ▸ dvd_add offset (period.mul_right b)
  have lower := divisor_pair_lower dvd (by omega)
  exact (not_lt_of_ge (lower.trans (pass k hk hklt))) many

theorem necessary_wheel {n : ℕ} (large : 97368 < n)
    (pass : ∀ k : ℕ, 0 < k → k < n → (n-k).divisors.card ≤ k+2) : 360360 ∣ n := by
  have wheel1 : 1 ∣ n := one_dvd _
  have wheel2 : 2 ∣ n := by
    obtain ⟨t,ht⟩ := wheel1
    have hlt := Nat.mod_lt t (by decide : 0 < 2)
    have hrep := Nat.mod_add_div t 2
    interval_cases h : t % 2
    · exact ⟨t/2,by omega⟩
    · exfalso
      apply wheel_residue_impossible (W:=1) (P:=2) (j:=1) (k:=1) (d:=2) large pass
      · exact ⟨t/2,by omega⟩
      all_goals decide
  have wheel4 : 4 ∣ n := by
    obtain ⟨t,ht⟩ := wheel2
    have hlt := Nat.mod_lt t (by decide : 0 < 2)
    have hrep := Nat.mod_add_div t 2
    interval_cases h : t % 2
    · exact ⟨t/2,by omega⟩
    · exfalso
      apply wheel_residue_impossible (W:=2) (P:=2) (j:=1) (k:=2) (d:=4) large pass
      · exact ⟨t/2,by omega⟩
      all_goals decide
  have wheel12 : 12 ∣ n := by
    obtain ⟨t,ht⟩ := wheel4
    have hlt := Nat.mod_lt t (by decide : 0 < 3)
    have hrep := Nat.mod_add_div t 3
    interval_cases h : t % 3
    · exact ⟨t/3,by omega⟩
    · exfalso
      apply wheel_residue_impossible (W:=4) (P:=3) (j:=1) (k:=1) (d:=3) large pass
      · exact ⟨t/3,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=4) (P:=3) (j:=2) (k:=2) (d:=6) large pass
      · exact ⟨t/3,by omega⟩
      all_goals decide
  have wheel24 : 24 ∣ n := by
    obtain ⟨t,ht⟩ := wheel12
    have hlt := Nat.mod_lt t (by decide : 0 < 2)
    have hrep := Nat.mod_add_div t 2
    interval_cases h : t % 2
    · exact ⟨t/2,by omega⟩
    · exfalso
      apply wheel_residue_impossible (W:=12) (P:=2) (j:=1) (k:=4) (d:=8) large pass
      · exact ⟨t/2,by omega⟩
      all_goals decide
  have wheel120 : 120 ∣ n := by
    obtain ⟨t,ht⟩ := wheel24
    have hlt := Nat.mod_lt t (by decide : 0 < 5)
    have hrep := Nat.mod_add_div t 5
    interval_cases h : t % 5
    · exact ⟨t/5,by omega⟩
    · exfalso
      apply wheel_residue_impossible (W:=24) (P:=5) (j:=1) (k:=4) (d:=10) large pass
      · exact ⟨t/5,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=24) (P:=5) (j:=2) (k:=3) (d:=15) large pass
      · exact ⟨t/5,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=24) (P:=5) (j:=3) (k:=2) (d:=10) large pass
      · exact ⟨t/5,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=24) (P:=5) (j:=4) (k:=1) (d:=5) large pass
      · exact ⟨t/5,by omega⟩
      all_goals decide
  have wheel360 : 360 ∣ n := by
    obtain ⟨t,ht⟩ := wheel120
    have hlt := Nat.mod_lt t (by decide : 0 < 3)
    have hrep := Nat.mod_add_div t 3
    interval_cases h : t % 3
    · exact ⟨t/3,by omega⟩
    · exfalso
      apply wheel_residue_impossible (W:=120) (P:=3) (j:=1) (k:=3) (d:=9) large pass
      · exact ⟨t/3,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=120) (P:=3) (j:=2) (k:=6) (d:=18) large pass
      · exact ⟨t/3,by omega⟩
      all_goals decide
  have wheel2520 : 2520 ∣ n := by
    obtain ⟨t,ht⟩ := wheel360
    have hlt := Nat.mod_lt t (by decide : 0 < 7)
    have hrep := Nat.mod_add_div t 7
    interval_cases h : t % 7
    · exact ⟨t/7,by omega⟩
    · exfalso
      apply wheel_residue_impossible (W:=360) (P:=7) (j:=1) (k:=3) (d:=21) large pass
      · exact ⟨t/7,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=360) (P:=7) (j:=2) (k:=6) (d:=42) large pass
      · exact ⟨t/7,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=360) (P:=7) (j:=3) (k:=2) (d:=14) large pass
      · exact ⟨t/7,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=360) (P:=7) (j:=4) (k:=5) (d:=35) large pass
      · exact ⟨t/7,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=360) (P:=7) (j:=5) (k:=1) (d:=7) large pass
      · exact ⟨t/7,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=360) (P:=7) (j:=6) (k:=4) (d:=14) large pass
      · exact ⟨t/7,by omega⟩
      all_goals decide
  have wheel27720 : 27720 ∣ n := by
    obtain ⟨t,ht⟩ := wheel2520
    have hlt := Nat.mod_lt t (by decide : 0 < 11)
    have hrep := Nat.mod_add_div t 11
    interval_cases h : t % 11
    · exact ⟨t/11,by omega⟩
    · exfalso
      apply wheel_residue_impossible (W:=2520) (P:=11) (j:=1) (k:=1) (d:=11) large pass
      · exact ⟨t/11,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=2520) (P:=11) (j:=2) (k:=2) (d:=22) large pass
      · exact ⟨t/11,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=2520) (P:=11) (j:=3) (k:=3) (d:=33) large pass
      · exact ⟨t/11,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=2520) (P:=11) (j:=4) (k:=4) (d:=22) large pass
      · exact ⟨t/11,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=2520) (P:=11) (j:=5) (k:=5) (d:=55) large pass
      · exact ⟨t/11,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=2520) (P:=11) (j:=6) (k:=6) (d:=66) large pass
      · exact ⟨t/11,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=2520) (P:=11) (j:=7) (k:=18) (d:=198) large pass
      · exact ⟨t/11,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=2520) (P:=11) (j:=8) (k:=8) (d:=44) large pass
      · exact ⟨t/11,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=2520) (P:=11) (j:=9) (k:=9) (d:=99) large pass
      · exact ⟨t/11,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=2520) (P:=11) (j:=10) (k:=10) (d:=110) large pass
      · exact ⟨t/11,by omega⟩
      all_goals decide
  have wheel360360 : 360360 ∣ n := by
    obtain ⟨t,ht⟩ := wheel27720
    have hlt := Nat.mod_lt t (by decide : 0 < 13)
    have hrep := Nat.mod_add_div t 13
    interval_cases h : t % 13
    · exact ⟨t/13,by omega⟩
    · exfalso
      apply wheel_residue_impossible (W:=27720) (P:=13) (j:=1) (k:=4) (d:=26) large pass
      · exact ⟨t/13,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=27720) (P:=13) (j:=2) (k:=8) (d:=52) large pass
      · exact ⟨t/13,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=27720) (P:=13) (j:=3) (k:=12) (d:=78) large pass
      · exact ⟨t/13,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=27720) (P:=13) (j:=4) (k:=3) (d:=39) large pass
      · exact ⟨t/13,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=27720) (P:=13) (j:=5) (k:=20) (d:=260) large pass
      · exact ⟨t/13,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=27720) (P:=13) (j:=6) (k:=24) (d:=312) large pass
      · exact ⟨t/13,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=27720) (P:=13) (j:=7) (k:=2) (d:=26) large pass
      · exact ⟨t/13,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=27720) (P:=13) (j:=8) (k:=6) (d:=78) large pass
      · exact ⟨t/13,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=27720) (P:=13) (j:=9) (k:=10) (d:=130) large pass
      · exact ⟨t/13,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=27720) (P:=13) (j:=10) (k:=1) (d:=13) large pass
      · exact ⟨t/13,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=27720) (P:=13) (j:=11) (k:=5) (d:=65) large pass
      · exact ⟨t/13,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=27720) (P:=13) (j:=12) (k:=9) (d:=117) large pass
      · exact ⟨t/13,by omega⟩
      all_goals decide
  exact wheel360360

theorem small_prime_filter {n k p : ℕ} (pass : (n-k).divisors.card ≤ k+2)
    (large : (k*p)*(k*p) < n-k) (many : k+2 < 2*(k*p).divisors.card) :
    ¬ k*p ∣ n-k := by
  intro dvd
  exact (not_lt_of_ge ((divisor_pair_lower dvd large).trans pass)) many

theorem reject_prime_at_shift {n k d p : ℕ} (pprime : p.Prime) (cop : d.Coprime p)
    (dvd : d ∣ n-k) (large : (d*p)*(d*p)<n-k)
    (count : (n-k).divisors.card≤k+2) (enough : k+2<4*d.divisors.card) : ¬p ∣ n-k := by
  intro bad
  have two : ArithmeticFunction.sigma 0 p = 2 := by
    simpa using ArithmeticFunction.sigma_zero_apply_prime_pow pprime (i := 1)
  have mul : (d*p).divisors.card=2*d.divisors.card := by
    simp only [← ArithmeticFunction.sigma_zero_apply]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cop,two,mul_comm]
  have lower := divisor_pair_lower (cop.mul_dvd_of_dvd_of_dvd dvd bad) large
  rw [mul] at lower
  omega

/- The 13 fixed offsets also occur in Veljanoski's public GPU search for
Erdős 647. Their residue exclusions follow here from one general estimate. -/
theorem thirteen_shift_sieve {n k p : ℕ}
    (largeN : 97368<n) (pass : ∀ k : ℕ, 0<k → k<n → (n-k).divisors.card≤k+2)
    (hk : k ∈ ({1,2,3,4,5,6,8,9,10,12,18,20,24} : Finset ℕ))
    (hp : p.Prime) (pbig : 13<p) (size : (k*p)*(k*p)<n-k) : ¬ p ∣ n-k := by
  have data : k ∣ 360360 ∧ 0<k ∧ k≤24 ∧ k+2<4*k.divisors.card := by
    fin_cases hk <;> decide
  have cop : k.Coprime p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    have hd : p ∣ 2*(2*(2*(3*(3*(5*(7*(11*13))))))) := h.trans data.1
    simp only [hp.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd | hd | hd
    all_goals exact (not_le_of_gt pbig) ((Nat.le_of_dvd (by decide) hd).trans (by decide))
  have kn := data.1.trans (necessary_wheel largeN pass)
  exact reject_prime_at_shift hp cop (Nat.dvd_sub kn (dvd_refl k)) size
    (pass k data.2.1 (by omega)) data.2.2.2

theorem fourteenth_shift {n : ℕ} (largeN : 97368<n)
    (pass : ∀ k : ℕ, 0<k → k<n → (n-k).divisors.card≤k+2) :
    (16 ∣ n-16) ∨ (896 ∣ n-56) ∨ (1920 ∣ n-120) := by
  have base := necessary_wheel largeN pass
  have eight : 8 ∣ n := dvd_trans (by decide : 8 ∣ 360360) base
  by_cases ok : 16 ∣ n
  · exact Or.inl (Nat.dvd_sub ok (dvd_refl _))
  have no32 : ¬32 ∣ n-8 := by
    intro h
    clear base eight ok
    have hs : 32*32 < n-8 := by omega
    have lower := divisor_pair_lower h hs
    have upper := pass 8 (by decide) (by omega)
    have val : (32:ℕ).divisors.card=6 := by decide
    omega
  have no64 : ¬64 ∣ n-24 := by
    intro h
    have three : 3 ∣ n-24 := Nat.dvd_sub (dvd_trans (by decide : 3 ∣ 360360) base) (by decide)
    have dvd : 192 ∣ n-24 := (by decide : Nat.Coprime 64 3).mul_dvd_of_dvd_of_dvd h three
    clear base eight ok no32
    have hs : 192*192 < n-24 := by omega
    have lower := divisor_pair_lower dvd hs
    have upper := pass 24 (by decide) (by omega)
    have val : (192:ℕ).divisors.card=14 := by decide
    omega
  have cases : 128 ∣ n-56 ∨ 128 ∣ n-120 := by
    clear base pass
    omega
  rcases cases with h | h
  · have seven : 7 ∣ n-56 := Nat.dvd_sub (dvd_trans (by decide : 7 ∣ 360360) base) (by decide)
    exact Or.inr (Or.inl ((by decide : Nat.Coprime 128 7).mul_dvd_of_dvd_of_dvd h seven))
  · have fifteen : 15 ∣ n-120 := Nat.dvd_sub (dvd_trans (by decide : 15 ∣ 360360) base) (by decide)
    exact Or.inr (Or.inr ((by decide : Nat.Coprime 128 15).mul_dvd_of_dvd_of_dvd h fifteen))

end OMA.R_Erdos647_erdos_647_R3
