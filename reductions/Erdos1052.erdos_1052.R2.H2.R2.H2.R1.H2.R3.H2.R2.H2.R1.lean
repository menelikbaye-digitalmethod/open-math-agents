import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H2_R2

/-! Removing two residual primes leaves a rational product just below one. The integral gap bounds the smaller removed prime whenever the remaining primes belong to a fixed finite set. Thus any family with two unbounded residual primes would also have a third unbounded prime in its support. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H2_R2_H2_R1

def H1 : Prop :=
  ∀ {x D U p q : ℕ}, 0 < p → p ≤ q →
    (x+1)*U*(p+1)*(q+1) < x*D*p*q →
    (x*D*p*q-(x+1)*U*(p+1)*(q+1))*p ≤ 2*(x*D*p*q) →
    p ≤ 5*D*(U+1)

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ l ∈ c.primeFactors, 2 ≤ c.factorization l) →
  ∀ j : ℕ, ∃ M : ℕ, ∀ (a : ℕ) (T : Finset ℕ),
    let b := 2^a*c
    let u := ∏ l ∈ b.primeFactors, (1+l^b.factorization l)
    let A := u * ∏ s ∈ T, (1+s)
    let B := (2*b) * ∏ s ∈ T, s
    let g := A.gcd B
    let n := A/g
    let d := B/g
    let k := (n+1).gcd d
    let y := (n+1)/k
    let v := d/k
    let e := (y-1)/2^j
    let C := (Finset.range (j+1)).image fun i : ℕ => 2^i*e+1
    let W := insert n (T ∪ C)
    5 ≤ a → 4 ≤ k → Even k → 2 ≤ e → c+1 < y → y = 2^j*e+1 →
    v = y+(2^(j+1)-1) → ¬ y ∣ u → ¬ e+1 ∣ 2^a+1 →
    Disjoint T C → n ∉ T ∪ C → 2*y-1 ∉ W → 4 ≤ W.card → W ⊆ Finset.Icc 3 u →
    (∀ s ∈ W, s.Prime ∧ ¬ s ∣ b) →
    (∃ t ∈ c.primeFactors, t ∣ e+2 ∧ j+3 ≤ t ∧ ∀ i ≤ j, ¬ t ∣ 2^(i+1)-1) →
    ∀ p ∈ T, ∀ q ∈ T, p < q → M < p → p ∣ v → q ∣ v →
      ∀ r ∈ T, r ≠ p → r ≠ q → r ≤ M

lemma normalizedPrimeProduct {a c : ℕ} (hc : Odd c) (ha : 0 < a) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) := by
  have hc0 : c ≠ 0 := by
    obtain ⟨k, rfl⟩ := hc
    omega
  have hpow0 : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hn2 : ¬ 2 ∣ c := fun h =>
    Nat.not_even_iff_odd.mpr hc (even_iff_two_dvd.mpr h)
  have hmem : 2 ∉ c.primeFactors := fun h => hn2 (Nat.dvd_of_mem_primeFactors h)
  have hs : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul hpow0 hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
      Finset.singleton_union]
  have hf := Nat.factorization_mul hpow0 hc0
  have htwo : (2 ^ a * c).factorization 2 = a := by
    simp [hf, Nat.prime_two.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hn2]
  rw [hs, Finset.prod_insert hmem, htwo, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : p ≠ 2 := fun h => hmem (h ▸ hp)
  simp [hf, Nat.prime_two.factorization_pow, hp2]

private theorem normalized_gap {A B n d k y v e j p : ℕ}
    (hB : 0 < B) (hAeq : n * A.gcd B = A) (hBeq : d * A.gcd B = B)
    (hn : y*k = n+1) (hd : v*k = d) (hk : 4 ≤ k)
    (hy : y = 2^j*e+1) (hv : v = y+(2^(j+1)-1))
    (hp : p.Prime) (hp2 : 2 < p) (pd : p ∣ v) :
    A < B ∧ (B-A)*p ≤ 2*B := by
  have pos := Nat.two_pow_pos j
  have hpow : 0 < 2^(j+1) := Nat.two_pow_pos _
  have vk : v = 2^j*(e+2) := by
    rw [hv, hy, pow_succ, Nat.mul_add]
    omega
  have pnd : ¬ p ∣ 2 := fun h => (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) h)
  have pe : p ≤ e+2 := Nat.le_of_dvd (by omega)
    ((hp.dvd_mul.mp (vk ▸ pd)).resolve_left (fun h => pnd (hp.dvd_of_dvd_pow h)))
  have hstep : 2^(j+1)-1+1 = 2*2^j := by rw [Nat.sub_add_cancel hpow, pow_succ]; omega
  have dd : d = n + (1+(2^(j+1)-1)*k) := by
    rw [← hd, hv, Nat.add_mul, hn]; omega
  have small : d-n ≤ 2*2^j*k := by
    rw [← hstep, Nat.add_mul, one_mul, dd]; omega
  have hgap : (d-n)*p ≤ 2*d := calc
    (d-n)*p ≤ (2*2^j*k)*(e+2) := Nat.mul_le_mul small pe
    _ = 2*d := by rw [← hd, vk]; ring
  have gp : 0 < A.gcd B := Nat.gcd_pos_of_pos_right _ hB
  obtain ⟨hA,hB'⟩ : A < B ∧ (B-A)*p = (d-n)*p*A.gcd B := by
    constructor
    · calc
        A = n * A.gcd B := hAeq.symm
        _ < d * A.gcd B := Nat.mul_lt_mul_of_pos_right (by omega) gp
        _ = B := hBeq
    · calc
        (B-A)*p = (d*A.gcd B - n*A.gcd B)*p := by rw [hAeq, hBeq]
        _ = (d-n)*p*A.gcd B := by rw [← Nat.sub_mul]; ring
  exact ⟨hA, by rw [hB']; calc
    (d-n)*p*A.gcd B ≤ (2*d)*A.gcd B := Nat.mul_le_mul_right _ hgap
    _ = 2*(d*A.gcd B) := by ring
    _ = 2*B := by rw [hBeq]⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H2_R2.H2 := by
  classical
  intro gap three c hc hcore j
  obtain ⟨M,hM⟩ := three c hc hcore j
  let U := ∏ l ∈ c.primeFactors, (1+l^c.factorization l)
  let bound := fun S : Finset ℕ => 5 * (2*c*∏s ∈ S, s) * (U*(∏s ∈ S, (1+s))+1)
  let K := ((Finset.range (M+1)).powerset).sup bound
  refine ⟨max 2 (max M K), ?_⟩
  intro a T b u A B g n d k y v e C W ha hk hke he hcy hy hv hfu hfb hTC hnT hW2 hW4 hWI hW ht
  have triple := hM a T ha hk hke he hcy hy hv hfu hfb hTC hnT hW2 hW4 hWI hW ht
  have sorted (p q : ℕ) (hp : p ∈ T) (hq : q ∈ T) (horder : p < q)
      (large : max 2 (max M K) < p) (pv : p ∣ v) (qv : q ∣ v) : False := by
    let S := (T.erase p).erase q
    have strip : ∀ (f : ℕ → ℕ), (∏ s ∈ T, f s) = f p * f q * ∏s ∈ S, f s := by
      intro f
      have qmem := Finset.mem_erase.mpr ⟨horder.ne', hq⟩
      calc
        _ = f p * ∏s ∈ T.erase p, f s := (Finset.mul_prod_erase T f hp).symm
        _ = f p * (f q * ∏s ∈ S, f s) := congrArg (f p * ·) (Finset.mul_prod_erase _ f qmem).symm
        _ = _ := by ring
    have bounded : S ⊆ Finset.range (M+1) := by
      intro r rS
      obtain ⟨rq,rT'⟩ := Finset.mem_erase.mp rS
      obtain ⟨rp,rT⟩ := Finset.mem_erase.mp rT'
      exact Finset.mem_range.mpr (by have := triple p hp q hq horder (by omega) pv qv r rT rp rq; omega)
    have vpos := hW p (Finset.mem_insert_of_mem (Finset.mem_union_left C hp))
    have tpos (s : ℕ) (hs : s ∈ T) : 0 < s :=
      (hW s (Finset.mem_insert_of_mem (Finset.mem_union_left C hs))).1.pos
    have cpos : 0 < c := by obtain ⟨m,hm⟩ := hc; omega
    have Bpos : 0 < B := by
      change 0 < 2*(2^a*c) * ∏s ∈ T, s
      exact Nat.mul_pos (by positivity)
        (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun s hs => (tpos s hs).ne'))
    obtain ⟨ltAB,close⟩ := normalized_gap Bpos
      (Nat.div_mul_cancel (Nat.gcd_dvd_left A B)) (Nat.div_mul_cancel (Nat.gcd_dvd_right A B))
      (Nat.div_mul_cancel (Nat.gcd_dvd_left (n+1) d)) (Nat.div_mul_cancel (Nat.gcd_dvd_right (n+1) d))
      hk hy hv vpos.1 (by omega) pv
    have norm : u = (2^a+1)*U := normalizedPrimeProduct hc (by omega : 0<a)
    have AA : A = (2^a+1)*(U*(∏s ∈ S, (1+s)))*(p+1)*(q+1) := by
      change u * (∏s ∈ T, (1+s)) = _
      rw [norm, strip (fun s => 1+s)]
      ring
    have BB : B = 2^a * (2*c*∏s ∈ S, s) * p * q := by
      change 2*(2^a*c) * (∏s ∈ T, s) = _
      rw [strip (fun s => s)]
      ring
    rw [AA, BB] at ltAB close
    have key : p ≤ bound S := gap vpos.1.pos horder.le ltAB close
    have last : bound S ≤ K := Finset.le_sup (f := bound) (Finset.mem_powerset.mpr bounded)
    omega
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨pT,lp,pv⟩ := Finset.mem_filter.mp hp
  obtain ⟨qT,lq,qv⟩ := Finset.mem_filter.mp hq
  rcases lt_trichotomy p q with h | h | h
  · exact (sorted p q pT qT h lp pv qv).elim
  · exact h
  · exact (sorted q p qT pT h lq qv pv).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H2_R2_H2_R1
