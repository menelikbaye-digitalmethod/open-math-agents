import OMAStatements.S_oeis_a249902

-- Credit: @bennybuoy
-- The prime-power and prime-length arguments below are from R1 by @physbuzz.
namespace OMA.R_oeis_a249902_R2
open ArithmeticFunction Finset

lemma sigma_ge (n : ℕ) (hn : 0 < n) : n ≤ sigma 1 n := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl n,hn.ne'⟩)

lemma power_of_sigma_prime (n : ℕ) (hs : (sigma 1 n).Prime) : IsPrimePow n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk => exact (isPrimePow_nat_iff _).mpr ⟨p,k,hp,hk,rfl⟩
  | zero => exact False.elim (Nat.not_prime_zero (by simpa using hs))
  | one => exact False.elim (Nat.not_prime_one (by simpa using hs))
  | coprime a b ha hb hab _ _ =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab] at hs
    have A := sigma_ge a (by omega)
    have B := sigma_ge b (by omega)
    exact False.elim (Nat.not_prime_mul (by omega) (by omega) hs)

lemma three_dvd (n : ℕ) (hn : 2 < n) (l : (2*n-1).Prime) (r : (2*n+1).Prime) :
    3 ∣ n := by
  have hd (x : ℕ) (hx : x.Prime) (gt : 3 < x) : ¬3 ∣ x := by
    intro div
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hx).mp div
    omega
  have nl := hd _ l (by omega)
  have nr := hd _ r (by omega)
  obtain ⟨t, ht⟩ : ∃ t, n = 3*t + n%3 := ⟨n/3, (Nat.div_add_mod n 3).symm⟩
  by_cases h : n%3 = 0
  · exact Nat.dvd_of_mod_eq_zero h
  have lim := Nat.mod_lt n (by decide : 0<3)
  rcases (by omega : n%3 = 1 ∨ n%3 = 2) with h1|h2
  · exact (nr ⟨2*t+1,by omega⟩).elim
  · exact (nl ⟨2*t+1,by omega⟩).elim

lemma sum_gt_one (x n : ℕ) (hx : 2 ≤ x) (hn : 2 ≤ n) :
    1 < ∑ i ∈ range n, x^i := by
  have le := Finset.single_le_sum (f := fun i : ℕ => x^i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 1 < n))
  simpa using lt_of_lt_of_le (by simpa using (show 1 < x by omega) : 1 < x^1) le

lemma prime_length (k : ℕ) (hk : 1 ≤ k) (hs : (sigma 1 (3^k)).Prime) : (k+1).Prime := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)] at hs
  by_contra no
  let a := (k+1).minFac
  let b := (k+1)/a
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have hab : a*b = k+1 := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hb : 2 ≤ b := ha.two_le.trans (Nat.minFac_le_div (by omega) no)
  have A := geom_sum_mul_add (2 : ℕ) a
  have C := geom_sum_mul_add (2 : ℕ) (k+1)
  have B := geom_sum_mul_of_one_le (x := (3:ℕ)^a) (Nat.one_le_pow _ _ (by decide)) b
  change (∑ i ∈ range a, 3^i) * 2 + 1 = 3^a at A
  change (∑ i ∈ range (k+1), 3^i) * 2 + 1 = 3^(k+1) at C
  rw [← pow_mul,hab,← A,← C] at B
  simp only [Nat.add_sub_cancel] at B
  have fac : (∑ i ∈ range (k+1), 3^i) =
      (∑ i ∈ range a, 3^i)*(∑ j ∈ range b, (3^a)^j) := by
    rw [A] at B
    nlinarith only [B]
  have pgt : 2 ≤ 3^a := (by decide : 2 ≤ 3).trans (Nat.le_self_pow ha.ne_zero _)
  rw [fac] at hs
  exact Nat.not_prime_mul (by have := sum_gt_one 3 a (by decide) ha.two_le; omega)
    (by have := sum_gt_one (3^a) b pgt hb; omega) hs

lemma root_shape (n : ℕ) (hn : 2 < n) (l : (2*n-1).Prime) (r : (2*n+1).Prime)
    (s : (sigma 1 n).Prime) : ∃ k : ℕ, 0 < k ∧ n = 3^k ∧ (k+1).Prime := by
  obtain ⟨p,k,hp,hk,eq⟩ := (isPrimePow_nat_iff _).mp (power_of_sigma_prime n s)
  have d := three_dvd n hn l r
  rw [← eq] at d
  have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
    ((by decide : Nat.Prime 3).dvd_of_dvd_pow d)
  subst p
  exact ⟨k,hk,eq.symm,prime_length k hk (eq.symm ▸ s)⟩


lemma transport_coprime {a b m : ℕ} (eq : a ≡ b [MOD m]) (h : a.Coprime m) : b.Coprime m := by
  change a % m = b % m at eq
  change Nat.gcd a m = 1 at h
  change Nat.gcd b m = 1
  rwa [Nat.gcd_comm b m, Nat.gcd_rec, ← eq, ← Nat.gcd_rec, Nat.gcd_comm]

/-- The factors of the wheel modulus are 7, 11, 31, 43, 71 and 211.
The residue of each neighbor modulo their product depends only on k modulo 210. -/
private lemma surviving_residues (k : ℕ) (big : 20 < k) (pe : (k+1).Prime)
    (l : (2*3^k-1).Prime) (r : (2*3^k+1).Prime) :
    k % 210 ∈ ([0, 30, 60, 150, 180] : List ℕ) ∨
    k % 210 ∈ ([12, 42, 72, 102, 192] : List ℕ) := by
  let t := k % 210
  let m : ℕ := 1537664821
  have unit : 3^210 ≡ 1 [MOD m] := by decide +kernel
  have per : 3^k ≡ 3^t [MOD m] := by
    have eq := (unit.pow (k/210)).mul_right (3^t)
    simpa only [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul, t] using eq
  have size : m < 2*3^k-1 := by
    have low : (3:ℕ)^21 ≤ 3^k := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at low
    dsimp [m]
    omega
  have cop (x d : ℕ) (h : x.Prime) (hd : 0 < d) (hx : d < x) : x.Coprime d :=
    h.coprime_iff_not_dvd.mpr fun div => (not_le_of_gt hx) (Nat.le_of_dvd hd div)
  have hc : (k+1).Coprime 210 := by
    change (k+1).Coprime (2*3*5*7)
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨cop _ _ pe (by decide) (by omega), cop _ _ pe (by decide) (by omega)⟩,
      cop _ _ pe (by decide) (by omega)⟩, cop _ _ pe (by decide) (by omega)⟩
  have ca := transport_coprime ((Nat.mod_modEq k 210).symm.add_right 1) hc
  have low (j : ℕ) : 1 ≤ 2*3^j := by have := Nat.one_le_pow j 3 (by decide); omega
  have cb := transport_coprime (Nat.ModEq.sub (low k) (low t) (per.mul_left 2) Nat.ModEq.rfl)
    (cop _ m l (by decide) size)
  have cc := transport_coprime ((per.mul_left 2).add_right 1) (cop _ m r (by decide) (by omega))
  have wheel : ∀ j : Fin 210, (j.val+1).Coprime 210 → (2*3^j.val-1).Coprime m →
      (2*3^j.val+1).Coprime m →
      j.val ∈ ([0, 30, 60, 150, 180] : List ℕ) ∨
      j.val ∈ ([12, 42, 72, 102, 192] : List ℕ) := by decide +kernel
  exact wheel ⟨t, Nat.mod_lt _ (by decide)⟩ ca cb cc

private lemma obstruct {x q : ℕ} (hp : x.Prime) (w : 1 < q ∧ q < x ∧ x%q=0) : False := by
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero w.2.2) with e | e <;> omega

/-- A table entry is a proper divisor of at least one of the four candidates. -/
private lemma check_progression {a b k : ℕ} (factors : List ℕ)
    (cert : ∀ t : Fin factors.length, let j := a*t.val+b; let q := factors[t.val]!;
      0 < j → j ≠ 2 → j < 1752 →
      (1 < q ∧ q < j+1 ∧ (j+1)%q=0) ∨
      (1 < q ∧ q < 2*3^j-1 ∧ (2*3^j-1)%q=0) ∨
      (1 < q ∧ q < 2*3^j+1 ∧ (2*3^j+1)%q=0) ∨
      (1 < q ∧ q < (3^(j+1)-1)/2 ∧ ((3^(j+1)-1)/2)%q=0))
    (i : Fin factors.length) (eq : a*i.val+b = k) (pos : 0 < k) (diff : k ≠ 2)
    (bound : k < 1752) (pe : (k+1).Prime) (l : (2*3^k-1).Prime)
    (r : (2*3^k+1).Prime) (s : ((3^(k+1)-1)/2).Prime) : False := by
  have h := cert i
  dsimp only at h
  rw [eq] at h
  rcases h pos diff bound with w | w | w | w
  · exact obstruct pe w
  · exact obstruct l w
  · exact obstruct r w
  · exact obstruct s w

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma finite_exponents (k : ℕ) (pos : 0 < k) (bound : k < 1752)
    (pe : (k+1).Prime) (l : (2*3^k-1).Prime) (r : (2*3^k+1).Prime)
    (s : ((3^(k+1)-1)/2).Prime) : k = 2 := by
  by_contra diff
  by_cases small : k ≤ 20
  · apply check_progression (a := 1) (b := 0)
      [1,2,1,2,7,2,31,2,3,2,7,2,353,2,3,2,7,2,11,2,3]
      (by decide +kernel) ⟨k, by simpa using (show k < 21 by omega)⟩
      (by simp) pos diff bound pe l r s
  have h := surviving_residues k (by omega) pe l r
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  have eq := Nat.div_add_mod k 210
  have hi : k/210 < 9 := by omega
  rcases h with (h | h | h | h | h) | (h | h | h | h | h)
  · exact check_progression (a := 210) (b := 0) [1, 17, 47, 1399, 23, 17, 13, 5441, 41]
      (by decide +kernel) ⟨k/210, hi⟩ (by simpa [h] using eq) pos diff bound pe l r s
  · exact check_progression (a := 210) (b := 30) [683, 107, 11, 113, 13, 23, 17, 19, 29]
      (by decide +kernel) ⟨k/210, hi⟩ (by simpa [h] using eq) pos diff bound pe l r s
  · exact check_progression (a := 210) (b := 60) [18121, 3253, 13, 17, 17, 11, 233, 17, 1979]
      (by decide +kernel) ⟨k/210, hi⟩ (by simpa [h] using eq) pos diff bound pe l r s
  · exact check_progression (a := 210) (b := 150) [1511, 19, 17, 11, 3251, 59, 17, 1753, 1]
      (by decide +kernel) ⟨k/210, hi⟩ (by simpa [h] using eq) pos diff bound pe l r s
  · exact check_progression (a := 210) (b := 180) [23, 17, 89, 17, 2999, 12203, 11, 13, 1]
      (by decide +kernel) ⟨k/210, hi⟩ (by simpa [h] using eq) pos diff bound pe l r s
  · exact check_progression (a := 210) (b := 12) [353, 110573161913, 127, 17, 59, 83, 19, 17, 127]
      (by decide +kernel) ⟨k/210, hi⟩ (by simpa [h] using eq) pos diff bound pe l r s
  · exact check_progression (a := 210) (b := 42) [17, 11, 521, 2657, 17, 601, 23, 17, 17]
      (by decide +kernel) ⟨k/210, hi⟩ (by simpa [h] using eq) pos diff bound pe l r s
  · exact check_progression (a := 210) (b := 72) [89, 17, 17, 19, 11, 17, 31, 263, 1]
      (by decide +kernel) ⟨k/210, hi⟩ (by simpa [h] using eq) pos diff bound pe l r s
  · exact check_progression (a := 210) (b := 102) [131, 23, 17, 89, 23, 223, 17, 11, 1]
      (by decide +kernel) ⟨k/210, hi⟩ (by simpa [h] using eq) pos diff bound pe l r s
  · exact check_progression (a := 210) (b := 192) [179, 13, 1777, 7079, 6007, 11, 431, 47, 1]
      (by decide +kernel) ⟨k/210, hi⟩ (by simpa [h] using eq) pos diff bound pe l r s

/-- For a prime length p > 3, a prime factor of the ternary repunit has
the form 2*p*a+1, since 3 has order p modulo that factor. The two steps
ask for a factor up to the square root in the surviving residue classes. -/
def H1 : Prop := ∀ k : ℕ, 1752 ≤ k → k % 210 ∈ ([0, 30, 60, 150, 180] : List ℕ) →
    (k+1).Prime → (2*3^k-1).Prime → (2*3^k+1).Prime →
    ∃ a : ℕ, 0 < a ∧ (2*(k+1)*a+1)^2 ≤ (3^(k+1)-1)/2 ∧
      3^(k+1) ≡ 1 [MOD 2*(k+1)*a+1]

def H2 : Prop := ∀ k : ℕ, 1752 ≤ k → k % 210 ∈ ([12, 42, 72, 102, 192] : List ℕ) →
    (k+1).Prime → (2*3^k-1).Prime → (2*3^k+1).Prime →
    ∃ a : ℕ, 0 < a ∧ (2*(k+1)*a+1)^2 ≤ (3^(k+1)-1)/2 ∧
      3^(k+1) ≡ 1 [MOD 2*(k+1)*a+1]

lemma sigma_three (k : ℕ) : sigma 1 (3^k) = (3^(k+1)-1)/2 := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  have h := geom_sum_mul_add (2 : ℕ) (k+1)
  change (∑ i ∈ range (k+1), 3^i)*2+1 = 3^(k+1) at h
  omega

private lemma factor_obstruction {k a : ℕ} (ha : 0 < a)
    (bound : (2*(k+1)*a+1)^2 ≤ (3^(k+1)-1)/2)
    (cong : 3^(k+1) ≡ 1 [MOD 2*(k+1)*a+1])
    (hs : ((3^(k+1)-1)/2).Prime) : False := by
  let d := 2*(k+1)*a+1
  have hd : 1 < d := by
    have hpos : 0 < 2*(k+1)*a := by positivity
    dsimp [d]
    omega
  have hc : d.Coprime 2 := Nat.coprime_two_right.mpr ⟨(k+1)*a, by dsimp [d]; ring⟩
  have div : d ∣ 3^(k+1)-1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow (k+1) 3 (by decide))).mp cong.symm
  have even : 2 ∣ 3^(k+1)-1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow (k+1) 3 (by decide))).mp
      (show 3^(k+1) ≡ 1 [MOD 2] by simpa using (show 3 ≡ 1 [MOD 2] by decide).pow (k+1)).symm
  rw [← Nat.div_mul_cancel even] at div
  have hdiv := hc.dvd_of_dvd_mul_right div
  change d^2 ≤ _ at bound
  rcases (Nat.dvd_prime hs).mp hdiv with h | h
  · omega
  · rw [← h] at bound
    nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a249902.main := by
  intro h₁ h₂
  ext n
  change (0 < n ∧ (2*n-1).Prime ∧ (2*n+1).Prime ∧ (sigma 1 n).Prime) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨pos,l,r,s⟩
    by_cases small : n ≤ 2
    · by_cases two : n=2
      · exact Or.inl two
      · have one : n=1 := by omega
        subst n
        exact False.elim (Nat.not_prime_one l)
    obtain ⟨k,hk,eq,he⟩ := root_shape n (by omega) l r s
    subst n
    rw [sigma_three] at s
    by_cases large : 1752 ≤ k
    · obtain h|h := surviving_residues k (by omega) he l r
      · obtain ⟨a, ha, hb, hc⟩ := h₁ k large h he l r
        exact (factor_obstruction ha hb hc s).elim
      · obtain ⟨a, ha, hb, hc⟩ := h₂ k large h he l r
        exact (factor_obstruction ha hb hc s).elim
    · have eq := finite_exponents k hk (by omega) he l r s
      subst k
      decide
  · rintro (rfl|rfl)
    · norm_num [sigma_one_apply, Nat.divisors]; decide +kernel
    · norm_num [sigma_one_apply, Nat.divisors]; decide +kernel

end OMA.R_oeis_a249902_R2
