import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R3

/-! A longest-head chain can only be entered by an eightfold shift or an odd part with an additional factor. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R3_H2_R1

/-- Among paths of a fixed length in a finite set, maximize the first vertex.
A compatible predecessor would increase it even after truncating the last edge. -/
private theorem maximal_head {S : Finset ℕ} {L : ℕ} {E : ℕ → ℕ → Prop}
    (smaller : ∀ x y, E x y → y < x)
    (f : ℕ → ℕ) (mem : ∀ i ≤ L, f i ∈ S) (edges : ∀ i < L, E (f i) (f (i+1))) :
    ∃ g : ℕ → ℕ, (∀ i ≤ L, g i ∈ S) ∧ (∀ i < L, E (g i) (g (i+1))) ∧
      L ≤ g 0 ∧ ∀ r ∈ S, ¬ E r (g 0) := by
  classical
  let T := S.filter fun x => ∃ g : ℕ → ℕ, g 0 = x ∧
    (∀ i ≤ L, g i ∈ S) ∧ ∀ i < L, E (g i) (g (i+1))
  have h0 : f 0 ∈ T := Finset.mem_filter.mpr ⟨mem 0 (by omega), f,rfl,mem,edges⟩
  have nonempty : T.Nonempty := ⟨_,h0⟩
  obtain ⟨g,hg,hm,he⟩ := (Finset.mem_filter.mp (T.max'_mem nonempty)).2
  have bound (i : ℕ) (hi : i ≤ L) : i + g i ≤ g 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hlt := smaller _ _ (he i (by omega))
      have hprev := ih (by omega)
      omega
  refine ⟨g,hm,he,by have := bound L le_rfl; omega,?_⟩
  intro r hr hpred
  let g' : ℕ → ℕ := fun n => Nat.casesOn n r g
  have gm (i : ℕ) (hi : i ≤ L) : g' i ∈ S := by
    cases i with
    | zero => exact hr
    | succ i => exact hm i (by omega)
  have ge (i : ℕ) (hi : i < L) : E (g' i) (g' (i+1)) := by
    cases i with
    | zero => exact hpred
    | succ i => exact he i (by omega)
  have gr : r ∈ T := Finset.mem_filter.mpr ⟨hr,g',rfl,gm,ge⟩
  have := T.le_max' r gr
  have := smaller _ _ hpred
  omega

private theorem excludes_two_power {p : ℕ} (hp : p.Prime) (res : p % 8 = 7) (a : ℕ) :
    ¬ p ∣ 2^a+1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hs : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (by omega)
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr hd
  push_cast at hz
  have hpow : (2 : ZMod p)^a = -1 := eq_neg_of_add_eq_zero_left hz
  have hneg := hs.pow a
  rw [hpow] at hneg
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hneg) (by omega)

/-- With odd part p congruent to 223, even exponents give a multiple of 3,
and exponents congruent to 1 modulo 4 give a multiple of 5. -/
private theorem classify_pure {p r : ℕ} (pr : r.Prime) (rs : p%480=223)
    (hlt : p < r) (oddpart : ordCompl[2] (1+r) = p) :
    r = 8*p-1 ∨ (32 ∣ 1+r ∧ r%480=223 ∧ (1+r).factorization 2%4=3) := by
  let k := (1+r).factorization 2
  have expand : 1+r = 2^k*p := by
    simpa only [← oddpart, k] using (Nat.ordProj_mul_ordCompl_eq_self (1+r) 2).symm
  have per (x y : ℕ) : 2^(x+4*y) ≡ 2^x [MOD 15] := by
    rw [pow_add,pow_mul]
    simpa using ((show 2^4 ≡ 1 [MOD 15] by decide).pow y).mul_left (2^x)
  have hm := (per (k%4) (k/4)).mul_right p
  rw [Nat.mod_add_div, ← expand] at hm
  change (1+r)%15 = (2^(k%4)*p)%15 at hm
  have n3 : ¬ 3 ∣ r := fun d => by have := (Nat.prime_dvd_prime_iff_eq (by decide) pr).mp d; omega
  have n5 : ¬ 5 ∣ r := fun d => by have := (Nat.prime_dvd_prime_iff_eq (by decide) pr).mp d; omega
  have hk : k%4=3 := by
    have hb := Nat.mod_lt k (by decide : 0<4)
    by_contra! hn
    have : k%4=0 ∨ k%4=1 ∨ k%4=2 := by omega
    rcases this with h | h | h <;> rw [h] at hm <;> norm_num at hm <;> omega
  by_cases hsmall : k=3
  · left; rw [hsmall] at expand; omega
  right
  have h7 : 7 ≤ k := by omega
  have hd : 32 ∣ 1+r := by
    rw [expand]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 5 ≤ k by omega)) p
  have h32 : r%32=31 := by omega
  rw [hk] at hm
  norm_num at hm
  have h15 : r%15=13 := by omega
  have crt : ∀ n : Fin 480, n.val%32=31 → n.val%15=13 → n.val=223 := by decide +kernel
  have hc := crt ⟨r%480,Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 480),
    Nat.mod_mod_of_dvd _ (by decide : 15 ∣ 480)] at hc
  exact ⟨hd,hc h32 h15,hk⟩

-- The same multiplicative split is used in Erdos1052.R2.H2.R9.H1.R2.
private theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) (2^a*c) = (2^a+1)*(fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  dsimp only
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

/-- The first vertex p has the predecessor 8p−1 in the prime set. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1 →
      ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
      (∀ i < L, f i % 480 = 223 ∧ f (i+1)%480 = 223 ∧ (1+f i).factorization 2%4 = 3) →
      8*f 0-1 ∈ S → False

/-- The first vertex properly divides the odd part of a larger prime plus one. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1 →
      ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
      (∀ i < L, f i % 480 = 223 ∧ f (i+1)%480 = 223 ∧ (1+f i).factorization 2%4 = 3) →
      (∃ r ∈ S, f 0 < r ∧ f 0 ∣ ordCompl[2] (1+r) ∧ f 0 < ordCompl[2] (1+r)) → False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R3.H2 := by
  intro pure mixed c hc hsq
  obtain ⟨A,hA⟩ := pure c hc hsq
  obtain ⟨B,hB⟩ := mixed c hc hsq
  let C := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let L := max (max A B) C + 1
  have lA : A ≤ L := by dsimp [L]; omega
  have lB : B ≤ L := by dsimp [L]; omega
  have lC : C < L := by dsimp [L]; omega
  refine ⟨L, ?_⟩
  intro a S b u ha size box primes eqn count f mem step phase
  let E := fun x y : ℕ => y < x ∧ (32 ∣ 1+x ∧ ordCompl[2] (1+x) = y) ∧
    (x%480=223 ∧ y%480=223 ∧ (1+x).factorization 2%4=3)
  have edges (i : ℕ) (hi : i < L) : E (f i) (f (i+1)) := by
    obtain ⟨hd,he⟩ := step i hi
    have h5 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+f i≠0)).mp
      (show 2^5 ∣ 1+f i from hd)
    have hpow := Nat.pow_le_pow_right (by decide : 0<2) h5
    have hmul := Nat.mul_le_mul_right (f (i+1)) hpow
    have hfac := Nat.ordProj_mul_ordCompl_eq_self (1+f i) 2
    change 2^((1+f i).factorization 2)*ordCompl[2](1+f i) = _ at hfac
    rw [he] at hfac
    have hyn := (primes _ (mem (i+1) (by omega))).1.two_le
    exact ⟨by omega,⟨hd,he⟩,phase i hi⟩
  obtain ⟨g,gm,ge,gb,noPrev⟩ := maximal_head (E := E) (fun _ _ h => h.1) f mem edges
  have gm0 := gm 0 (by omega)
  have pp := (primes _ gm0).1
  have res := (ge 0 (by omega)).2.2.1
  have hu : u=(1+2^a)*C := by
    simpa only [u,b,C,Nat.add_comm (2^a) 1] using
      sigma_power_two_times (a := a) (by omega) hc (by rintro rfl; exact Nat.not_odd_zero hc)
  have dvdR := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x : ℕ => x) gm0) (2*b)
  rw [← eqn, hu] at dvdR
  obtain hf | hf := pp.dvd_mul.mp dvdR
  · rcases pp.dvd_mul.mp hf with h2 | hC
    · exact excludes_two_power pp (by omega) a (by simpa only [Nat.add_comm 1] using h2)
    · have Cpos : 0<C := Finset.prod_pos (by intros; positivity)
      have := Nat.le_of_dvd Cpos hC
      omega
  obtain ⟨r,hr,hrd⟩ := pp.prime.exists_mem_finset_dvd hf
  have hle := Nat.le_of_dvd (by omega : 0 < 1+r) hrd
  have hgt : g 0 < r := by
    have ho := (primes r hr).1.eq_two_or_odd
    have hne : r ≠ g 0 := by
      intro e; rw [e] at hrd
      have hd : g 0 ∣ 1 := (Nat.dvd_add_left (dvd_refl (g 0))).mp hrd
      have := Nat.le_of_dvd (by decide : 0<1) hd
      omega
    omega
  by_cases he : ordCompl[2] (1+r) = g 0
  · rcases classify_pure (primes r hr).1 res hgt he with eight | ⟨hd,hres,hk⟩
    · apply hA a S ha size box primes eqn count g (fun i hi => gm i (by omega))
        (fun i hi => (ge i (by omega)).2.1) (fun i hi => (ge i (by omega)).2.2)
      simpa only [← eight] using hr
    · exact noPrev r hr ⟨hgt,⟨hd,he⟩,hres,res,hk⟩
  · have fac := Nat.ordProj_mul_ordCompl_eq_self (1+r) 2
    change 2^((1+r).factorization 2)*ordCompl[2](1+r) = _ at fac
    rw [← fac] at hrd
    have hdiv : g 0 ∣ ordCompl[2] (1+r) := by
      rcases pp.dvd_mul.mp hrd with h2 | hh
      · have two := pp.dvd_of_dvd_pow h2
        have := Nat.le_of_dvd (by decide : 0<2) two
        omega
      · exact hh
    have low := Nat.le_of_dvd (Nat.ordCompl_pos 2 (by omega : 1+r ≠ 0)) hdiv
    exact hB a S ha size box primes eqn count g (fun i hi => gm i (by omega))
      (fun i hi => (ge i (by omega)).2.1) (fun i hi => (ge i (by omega)).2.2)
      ⟨r,hr,hgt,hdiv,by omega⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R3_H2_R1
