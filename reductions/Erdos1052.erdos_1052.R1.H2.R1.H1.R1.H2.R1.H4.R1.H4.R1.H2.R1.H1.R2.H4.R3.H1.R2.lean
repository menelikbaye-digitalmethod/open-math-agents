import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3
/-! Prime-power obstructions for the exponent of 2 in the repeated-17 branch. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R2

def H1 : Prop :=
  ∃ A : ℕ, ∀ n m : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 5 ∣ n → 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ∉ ({2,3,5,7,13,17} : Finset ℕ) → 64 < p) →
    (67 ∣ n → ∀ p ∈ n.primeFactors, p ∉ ({2,3,5,7,13,17,67} : Finset ℕ) → 1450 < p) →
    padicValNat 2 n = 4*m → m.Prime → 251 ≤ m →
    (∃ q : ℕ, q.Prime ∧ 100000 < q ∧ q ∣ n ∧ q ∣ 2^(padicValNat 2 n)+1 ∧
      ¬ q ∣ 17^(n.factorization 17)+1 ∧ 24*m ∣ q-1 ∧ 24*m^2 < (m.log2+3)*q ∧ orderOf (-(16 : ZMod q)) = m) → (∃ q : ℕ, q.Prime ∧ q ∣ 2^(padicValNat 2 n)+1 ∧ q ≤ A ∧ 24*m ∣ q-1)

def H2 : Prop :=
  ∃ A : ℕ, ∀ n m : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 5 ∣ n → 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ∉ ({2,3,5,7,13,17} : Finset ℕ) → 64 < p) →
    (67 ∣ n → ∀ p ∈ n.primeFactors, p ∉ ({2,3,5,7,13,17,67} : Finset ℕ) → 1450 < p) →
    padicValNat 2 n = 4*m → ¬ m.Prime → 63001 ≤ m →
    (∀ r : ℕ, r.Prime → r ∣ m → 251 ≤ r) →
    (∀ r j : ℕ, r.Prime → r^(j+1) ∣ m →
      let M := r^(j+1)
      ∃ q : ℕ, q.Prime ∧ 100000 < q ∧ q ∣ n ∧ q ∣ 2^(padicValNat 2 n)+1 ∧
      ¬ q ∣ 17^(n.factorization 17)+1 ∧ 24*M ∣ q-1 ∧ 24*M^2 < (M.log2+3)*q ∧ orderOf (-(16 : ZMod q)) = M) → (∀ r j : ℕ, r.Prime → r^(j+1) ∣ m → ∃ q : ℕ, q.Prime ∧
      q ∣ 2^(padicValNat 2 n)+1 ∧ q ≤ A ∧ 24*r^(j+1) ∣ q-1)

section
private lemma arithmetic_context {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ha : padicValNat 2 n % 8 = 4) (h7 : 7 ∣ n) (present : 5 ∣ n ∨ 11 ∣ n) :
    (2^(padicValNat 2 n)+1 ∣ n) ∧ 5 ≤ padicValNat 2 n ∧
    (∀ q p : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → p.Prime → p ≠ 2 → p ≠ 17 →
        p ∣ n → q ∣ p+1 → q ∣ n) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 11 → p ≠ 17 → p ∣ n → p%3 ≠ 2) := by
  classical
  let a := padicValNat 2 n
  have pr : Nat.Prime 17 := by decide
  obtain ⟨hzn,hs⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' rep
  obtain ⟨hP,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨pr,hzn,h.2.ne'⟩) (by decide) hs
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({17} : Finset ℕ))
  have hn (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2).2.1
  have hm (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h17 : p ≠ 17) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩⟩,
      by simpa using h17⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17^n.factorization 17 → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc pr).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨close,_,unique,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK E
  have two : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have twoMem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr (by dsimp [a] at two; omega),h.2.ne'⟩
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  let f := fun p : ℕ => 1+p^n.factorization p
  have seed : 2^a+1 ∣ 2*n := by
    rw [← bal, ← two, Nat.add_comm]
    exact Finset.dvd_prod_of_mem f twoMem
  have ea : 0 < a := by dsimp [a]; omega
  have seedOdd : Odd (2^a+1) := by
    have ev := dvd_pow_self 2 ea.ne'
    rw [Nat.odd_iff]; omega
  have h3mem : 3 ∈ P := by
    rcases present with hd | hd
    · exact close 3 (by decide) (by decide) (by decide) 5 (hm 5 (by decide) (by decide) (by decide) hd) (by decide)
    · exact close 3 (by decide) (by decide) (by decide) 11 (hm 11 (by decide) (by decide) (by decide) hd) (by decide)
  have mem (p : ℕ) (hp : p.Prime) (hd : p ∣ n) := Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩
  have sm (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h17 : p ≠ 17) (hd : p ∣ n) :
      f p = 1+p := by dsimp [f]; rw [hs _ (mem _ hp hd) h2 h17,pow_one]
  have f3 := sm 3 (by decide) (by decide) (by decide) (hn 3 h3mem)
  have f7 := sm 7 (by decide) (by decide) (by decide) h7
  have sub (x : ℕ) (xp : x.Prime) (xd : x ∣ n) : ({3,7,x} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact mem _ (by decide) (hn 3 h3mem)
    · exact mem _ (by decide) h7
    · exact mem _ xp xd
  have v : 64 ∣ 2*n := by
    rw [← bal]
    rcases present with hd | hd
    · apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ f (sub 5 (by decide) hd))
      have f5 := sm 5 (by decide) (by decide) (by decide) hd
      norm_num [Finset.prod_insert,Finset.prod_singleton,f3,f7,f5]
    · apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ f (sub 11 (by decide) hd))
      have f11 := sm 11 (by decide) (by decide) (by decide) hd
      norm_num [Finset.prod_insert,Finset.prod_singleton,f3,f7,f11]
  have v5 := (Nat.prime_two.pow_dvd_iff_le_factorization h.2.ne').mp (show 2^5 ∣ n by omega)
  rw [two] at v5
  refine ⟨seedOdd.coprime_two_right.dvd_of_dvd_mul_left seed,v5,?_,?_⟩
  · intro q p qp q2 q17 pp p2 p17 pn hd
    exact hn q (close q qp q2 (by simpa using q17) p (hm p pp p2 p17 pn) hd)
  · intro p pp p2 p5 p11 p17 pn rem
    have pm := hm p pp p2 p17 pn
    rcases present with hd | hd
    · exact p5 (unique 3 (by decide) (by decide) (by decide) p pm 5
        (hm 5 (by decide) (by decide) (by decide) hd) (by omega) (by decide))
    · exact p11 (unique 3 (by decide) (by decide) (by decide) p pm 11
        (hm 11 (by decide) (by decide) (by decide) hd) (by omega) (by decide))

private lemma seed_squarefree {n a : ℕ} (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (seed : 2^a+1 ∣ n) (ha : 0 < a) (h17 : ¬17 ∣ a) : Squarefree (2^a+1) := by
  have periodic := (show 2^136 ≡ 1 [MOD 289] by decide +kernel).pow (a/136)
  have modpow : 2^a ≡ 2^(a%136) [MOD 289] := by
    calc 2^a = 2^(136*(a/136)+a%136) := by rw [Nat.div_add_mod]
         _ = (2^136)^(a/136)*2^(a%136) := by rw [pow_add,pow_mul]
         _ ≡ 1^(a/136)*2^(a%136) [MOD 289] := periodic.mul_right _
         _ = _ := by simp
  have no : ¬ 289 ∣ 2^a+1 := by
    intro d
    have hd := Nat.mod_eq_zero_of_dvd d
    have eq := (modpow.add_right 1)
    have tab : ∀ i : Fin 136, (2^i.val+1)%289 = 0 → i.val%17 = 0 := by decide +kernel
    change (2^a+1)%289 = (2^(a%136)+1)%289 at eq
    have val := tab ⟨a%136,by omega⟩ (eq.symm.trans hd)
    change a%136%17=0 at val
    omega
  refine Nat.squarefree_iff_prime_squarefree.mpr ?_
  intro q qp dbl
  have qd : q ∣ 2^a+1 := (dvd_mul_right q q).trans dbl
  have even := dvd_pow_self 2 ha.ne'
  have q2 : q ≠ 2 := by rintro rfl; omega
  have eq := (rep q).mp ⟨qp,q2,by simpa only [pow_two] using dbl.trans seed⟩
  subst q
  exact no dbl


private lemma factor_list {L : List (ℕ × ℕ)} {q : ℕ} (hq : q.Prime)
    (hp : ∀ t ∈ L, Nat.Prime t.1)
    (hd : q ∣ (L.map (fun t => t.1^t.2)).prod) : q ∈ L.map Prod.fst := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons t L ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hp t (by simp))).mp (hq.dvd_of_dvd_pow h)))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hp x (by simp [hx])) h))

private lemma digit_power (n g : ℕ) (digits : List ℕ) (a v : ℕ)
    (h : (v : ZMod n) = (g : ZMod n)^a) :
    ((digits.foldl (fun x d => (x^16*g^d)%n) v : ℕ) : ZMod n) =
      (g : ZMod n)^(digits.foldl (fun x d => x*16+d) a) := by
  induction digits generalizing a v with
  | nil => exact h
  | cons d t ih =>
    apply ih
    rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,h,pow_add,pow_mul]

private lemma hex_certificate {n g : ℕ} (top : List ℕ)
    (L : List ((ℕ × ℕ) × List ℕ))
    (eqn : n-1 = ((L.map Prod.fst).map (fun t => t.1^t.2)).prod)
    (primes : ∀ t ∈ L.map Prod.fst, Nat.Prime t.1)
    (one : top.foldl (fun x d => x*16+d) 0 = n-1 ∧ top.foldl (fun x d => (x^16*g^d)%n) 1 = 1)
    (rest : L.all (fun t => decide (t.2.foldl (fun x d => x*16+d) 0 = (n-1)/t.1.1 ∧
      t.2.foldl (fun x d => (x^16*g^d)%n) 1 % n ≠ 1 % n)) = true) : Nat.Prime n := by
  have dp (D : List ℕ) := digit_power n g D 0 1 (by simp)
  apply lucas_primality n (g : ZMod n)
  · have val := dp top
    rw [one.1,one.2,Nat.cast_one] at val
    exact val.symm
  · intro q qp qd bad
    rw [eqn] at qd
    obtain ⟨x,hx,ex⟩ := List.mem_map.mp (factor_list qp primes qd)
    obtain ⟨t,ht,et⟩ := List.mem_map.mp hx
    have vc := of_decide_eq_true (List.all_eq_true.mp rest t ht)
    have val := dp t.2
    have hq : t.1.1=q := et ▸ ex
    rw [vc.1,hq,bad] at val
    exact vc.2 ((ZMod.natCast_eq_natCast_iff _ 1 n).mp (by simpa using val))

/-- Generate the hexadecimal exponent digits for the larger Lucas certificates. -/
private def certificateDigits (n : ℕ) : List ℕ :=
  (List.range (n.log2/4+1)).reverse.map (fun i => (n >>> (4*i))%16)

private lemma compressed_certificate {n g : ℕ} (factors : List (ℕ × ℕ))
    (eqn : n-1=(factors.map (fun t => t.1^t.2)).prod)
    (primes : ∀ t ∈ factors, Nat.Prime t.1)
    (one : (certificateDigits (n-1)).foldl (fun x d => x*16+d) 0 = n-1 ∧
      (certificateDigits (n-1)).foldl (fun x d => (x^16*g^d)%n) 1=1)
    (rest : (factors.map (fun t => (t,certificateDigits ((n-1)/t.1)))).all
      (fun t => decide (t.2.foldl (fun x d => x*16+d) 0=(n-1)/t.1.1 ∧
       t.2.foldl (fun x d => (x^16*g^d)%n) 1 % n ≠ 1%n))=true) : n.Prime := by
  apply hex_certificate (g:=g) (certificateDigits (n-1))
    (factors.map (fun t => (t,certificateDigits ((n-1)/t.1)))) _ _ one rest
  · simpa [Function.comp_def] using eqn
  · simpa [Function.comp_def] using primes

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_16823 : Nat.Prime 16823 := by
  apply compressed_certificate (g := 5) [(2,1),(13,1),(647,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_21211 : Nat.Prime 21211 := by
  apply compressed_certificate (g := 2) [(2,1),(3,1),(5,1),(7,1),(101,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_25793 : Nat.Prime 25793 := by
  apply compressed_certificate (g := 3) [(2,6),(13,1),(31,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_26717 : Nat.Prime 26717 := by
  apply compressed_certificate (g := 2) [(2,2),(6679,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_28751 : Nat.Prime 28751 := by
  apply compressed_certificate (g := 14) [(2,1),(5,4),(23,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_36767 : Nat.Prime 36767 := by
  apply compressed_certificate (g := 5) [(2,1),(31,1),(593,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_38737 : Nat.Prime 38737 := by
  apply compressed_certificate (g := 5) [(2,4),(3,2),(269,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_40577 : Nat.Prime 40577 := by
  apply compressed_certificate (g := 3) [(2,7),(317,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_56533 : Nat.Prime 56533 := by
  apply compressed_certificate (g := 5) [(2,2),(3,1),(7,1),(673,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_63533 : Nat.Prime 63533 := by
  apply compressed_certificate (g := 3) [(2,2),(7,1),(2269,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_65537 : Nat.Prime 65537 := by
  apply compressed_certificate (g := 3) [(2,16)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl
    exact (by norm_num : Nat.Prime 2)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_71347 : Nat.Prime 71347 := by
  apply compressed_certificate (g := 2) [(2,1),(3,1),(11,1),(23,1),(47,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_80513 : Nat.Prime 80513 := by
  apply compressed_certificate (g := 3) [(2,7),(17,1),(37,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_96497 : Nat.Prime 96497 := by
  apply compressed_certificate (g := 3) [(2,4),(37,1),(163,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_101653 : Nat.Prime 101653 := by
  apply compressed_certificate (g := 5) [(2,2),(3,1),(43,1),(197,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_107773 : Nat.Prime 107773 := by
  apply compressed_certificate (g := 2) [(2,2),(3,1),(7,1),(1283,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_116131 : Nat.Prime 116131 := by
  apply compressed_certificate (g := 2) [(2,1),(3,1),(5,1),(7,2),(79,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_121283 : Nat.Prime 121283 := by
  apply compressed_certificate (g := 5) [(2,1),(7,1),(8663,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_128291 : Nat.Prime 128291 := by
  apply compressed_certificate (g := 2) [(2,1),(5,1),(12829,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_129749 : Nat.Prime 129749 := by
  apply compressed_certificate (g := 2) [(2,2),(163,1),(199,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_130267 : Nat.Prime 130267 := by
  apply compressed_certificate (g := 5) [(2,1),(3,2),(7237,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_226697 : Nat.Prime 226697 := by
  apply compressed_certificate (g := 3) [(2,3),(43,1),(659,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_229153 : Nat.Prime 229153 := by
  apply compressed_certificate (g := 15) [(2,5),(3,1),(7,1),(11,1),(31,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_266837 : Nat.Prime 266837 := by
  apply compressed_certificate (g := 2) [(2,2),(19,1),(3511,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_430139 : Nat.Prime 430139 := by
  apply compressed_certificate (g := 2) [(2,1),(431,1),(499,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_500177 : Nat.Prime 500177 := by
  apply compressed_certificate (g := 3) [(2,4),(43,1),(727,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_580837 : Nat.Prime 580837 := by
  apply compressed_certificate (g := 5) [(2,2),(3,1),(97,1),(499,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_953431 : Nat.Prime 953431 := by
  apply compressed_certificate (g := 3) [(2,1),(3,1),(5,1),(61,1),(521,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_971851 : Nat.Prime 971851 := by
  apply compressed_certificate (g := 3) [(2,1),(3,1),(5,2),(11,1),(19,1),(31,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1416167 : Nat.Prime 1416167 := by
  apply compressed_certificate (g := 5) [(2,1),(71,1),(9973,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1460773 : Nat.Prime 1460773 := by
  apply compressed_certificate (g := 7) [(2,2),(3,2),(40577,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_40577
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2099863 : Nat.Prime 2099863 := by
  apply compressed_certificate (g := 3) [(2,1),(3,2),(43,1),(2713,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2234417 : Nat.Prime 2234417 := by
  apply compressed_certificate (g := 3) [(2,4),(359,1),(389,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2894911 : Nat.Prime 2894911 := by
  apply compressed_certificate (g := 3) [(2,1),(3,1),(5,1),(96497,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_96497
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_3994121 : Nat.Prime 3994121 := by
  apply compressed_certificate (g := 3) [(2,3),(5,1),(13,1),(7681,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_5304641 : Nat.Prime 5304641 := by
  apply compressed_certificate (g := 3) [(2,6),(5,1),(11,2),(137,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_17161759 : Nat.Prime 17161759 := by
  apply compressed_certificate (g := 3) [(2,1),(3,2),(953431,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_953431
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_17875337 : Nat.Prime 17875337 := by
  apply compressed_certificate (g := 3) [(2,3),(2234417,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · norm_num
    · exact prime_2234417
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_25781083 : Nat.Prime 25781083 := by
  apply compressed_certificate (g := 5) [(2,1),(3,1),(37,1),(116131,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_116131
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_79882421 : Nat.Prime 79882421 := by
  apply compressed_certificate (g := 2) [(2,2),(5,1),(3994121,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_3994121
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_117085139 : Nat.Prime 117085139 := by
  apply compressed_certificate (g := 2) [(2,1),(73,1),(787,1),(1019,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_119782433 : Nat.Prime 119782433 := by
  apply compressed_certificate (g := 3) [(2,5),(7,1),(11,1),(173,1),(281,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_128083471 : Nat.Prime 128083471 := by
  apply compressed_certificate (g := 3) [(2,1),(3,1),(5,1),(307,1),(13907,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_160214521 : Nat.Prime 160214521 := by
  apply compressed_certificate (g := 7) [(2,3),(3,1),(5,1),(359,1),(3719,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_164892691 : Nat.Prime 164892691 := by
  apply compressed_certificate (g := 10) [(2,1),(3,2),(5,1),(17,1),(107773,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_107773
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_184481113 : Nat.Prime 184481113 := by
  apply compressed_certificate (g := 15) [(2,3),(3,1),(37,1),(83,1),(2503,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_231769777 : Nat.Prime 231769777 := by
  apply compressed_certificate (g := 5) [(2,4),(3,1),(7,1),(37,1),(103,1),(181,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_414570151 : Nat.Prime 414570151 := by
  apply compressed_certificate (g := 3) [(2,1),(3,5),(5,2),(149,1),(229,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_490520489 : Nat.Prime 490520489 := by
  apply compressed_certificate (g := 3) [(2,3),(5233,1),(11717,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_616318177 : Nat.Prime 616318177 := by
  apply compressed_certificate (g := 5) [(2,5),(3,1),(37,1),(167,1),(1039,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_670297921 : Nat.Prime 670297921 := by
  apply compressed_certificate (g := 7) [(2,6),(3,1),(5,1),(37,1),(113,1),(167,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_859638761 : Nat.Prime 859638761 := by
  apply compressed_certificate (g := 3) [(2,3),(5,1),(37,1),(580837,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_580837
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1406926747 : Nat.Prime 1406926747 := by
  apply compressed_certificate (g := 2) [(2,1),(3,5),(2894911,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2894911
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1562147729 : Nat.Prime 1562147729 := by
  apply compressed_certificate (g := 3) [(2,4),(4603,1),(21211,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_21211
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2491255997 : Nat.Prime 2491255997 := by
  apply compressed_certificate (g := 2) [(2,2),(9803,1),(63533,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_63533
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2931542417 : Nat.Prime 2931542417 := by
  apply compressed_certificate (g := 3) [(2,4),(11,1),(1913,1),(8707,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_3855260977 : Nat.Prime 3855260977 := by
  apply compressed_certificate (g := 5) [(2,4),(3,1),(7,1),(43,1),(266837,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_266837
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_6877110089 : Nat.Prime 6877110089 := by
  apply compressed_certificate (g := 3) [(2,3),(859638761,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · norm_num
    · exact prime_859638761
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_11855874553 : Nat.Prime 11855874553 := by
  apply compressed_certificate (g := 5) [(2,3),(3,1),(41,1),(1283,1),(9391,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_33045535519 : Nat.Prime 33045535519 := by
  apply compressed_certificate (g := 3) [(2,1),(3,1),(43,1),(128083471,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_128083471
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_35303273521 : Nat.Prime 35303273521 := by
  apply compressed_certificate (g := 19) [(2,4),(3,1),(5,1),(79,1),(1303,1),(1429,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_43872038849 : Nat.Prime 43872038849 := by
  apply compressed_certificate (g := 3) [(2,6),(11,1),(41,1),(307,1),(4951,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_106358882131 : Nat.Prime 106358882131 := by
  apply compressed_certificate (g := 3) [(2,1),(3,2),(5,1),(809,1),(1460773,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1460773
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_172186773197 : Nat.Prime 172186773197 := by
  apply compressed_certificate (g := 2) [(2,2),(139,1),(8423,1),(36767,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_36767
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_487824887233 : Nat.Prime 487824887233 := by
  apply compressed_certificate (g := 5) [(2,6),(3,5),(1091,1),(28751,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_28751
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_715219449257 : Nat.Prime 715219449257 := by
  apply compressed_certificate (g := 3) [(2,3),(13,1),(6877110089,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_6877110089
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1150846739177 : Nat.Prime 1150846739177 := by
  apply compressed_certificate (g := 3) [(2,3),(347,1),(414570151,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_414570151
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1181818467481 : Nat.Prime 1181818467481 := by
  apply compressed_certificate (g := 13) [(2,3),(3,1),(5,1),(7,1),(1406926747,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1406926747
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1759217765581 : Nat.Prime 1759217765581 := by
  apply compressed_certificate (g := 6) [(2,2),(3,3),(5,1),(11,1),(31,1),(41,1),(43,1),(5419,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2543176502813 : Nat.Prime 2543176502813 := by
  apply compressed_certificate (g := 2) [(2,2),(11,1),(37,1),(1562147729,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1562147729
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2932031007403 : Nat.Prime 2932031007403 := by
  apply compressed_certificate (g := 3) [(2,1),(3,1),(7,2),(43,1),(127,1),(337,1),(5419,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_10802801697427 : Nat.Prime 10802801697427 := by
  apply compressed_certificate (g := 2) [(2,1),(3,2),(17,1),(35303273521,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_35303273521
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_46571330499581 : Nat.Prime 46571330499581 := by
  apply compressed_certificate (g := 2) [(2,2),(5,1),(130267,1),(17875337,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_130267
    · exact prime_17875337
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_53807065687951 : Nat.Prime 53807065687951 := by
  apply compressed_certificate (g := 6) [(2,1),(3,1),(5,2),(47,1),(131,1),(257,1),(226697,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_226697
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_119992081455319 : Nat.Prime 119992081455319 := by
  apply compressed_certificate (g := 3) [(2,1),(3,1),(121283,1),(164892691,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_121283
    · exact prime_164892691
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_550340348533427 : Nat.Prime 550340348533427 := by
  apply compressed_certificate (g := 2) [(2,1),(11,1),(757,1),(33045535519,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_33045535519
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_661225890731381 : Nat.Prime 661225890731381 := by
  apply compressed_certificate (g := 2) [(2,2),(5,1),(13,1),(2543176502813,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2543176502813
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_701037741981271 : Nat.Prime 701037741981271 := by
  apply compressed_certificate (g := 12) [(2,1),(3,1),(5,1),(43,1),(6803,1),(79882421,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_79882421
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1515091275310643 : Nat.Prime 1515091275310643 := by
  apply compressed_certificate (g := 2) [(2,1),(641,1),(1181818467481,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1181818467481
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_8111309451846641 : Nat.Prime 8111309451846641 := by
  apply compressed_certificate (g := 3) [(2,4),(5,1),(13,1),(2357,1),(25793,1),(128291,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_25793
    · exact prime_128291
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_12375752136761179 : Nat.Prime 12375752136761179 := by
  apply compressed_certificate (g := 3) [(2,1),(3,3),(11,3),(172186773197,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_172186773197
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_42926547185607307 : Nat.Prime 42926547185607307 := by
  apply compressed_certificate (g := 3) [(2,1),(3,1),(13,1),(550340348533427,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_550340348533427
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_43464340002838801 : Nat.Prime 43464340002838801 := by
  apply compressed_certificate (g := 13) [(2,4),(3,1),(5,2),(193,1),(401,1),(3607,1),(129749,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_129749
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_64082150767423457 : Nat.Prime 64082150767423457 := by
  apply compressed_certificate (g := 3) [(2,5),(43,1),(46571330499581,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_46571330499581
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_99183883609707151 : Nat.Prime 99183883609707151 := by
  apply compressed_certificate (g := 15) [(2,1),(3,1),(5,2),(661225890731381,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_661225890731381
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_148509025641134149 : Nat.Prime 148509025641134149 := by
  apply compressed_certificate (g := 2) [(2,2),(3,1),(12375752136761179,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_12375752136761179
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_219974503780354777 : Nat.Prime 219974503780354777 := by
  apply compressed_certificate (g := 5) [(2,3),(3,1),(53,1),(79,1),(263,1),(419,1),(2687,1),(7393,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_19602880710043505617 : Nat.Prime 19602880710043505617 := by
  apply compressed_certificate (g := 11) [(2,4),(3,3),(7,1),(73,1),(2347,1),(26717,1),(1416167,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_26717
    · exact prime_1416167
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_6963303732703100243107 : Nat.Prime 6963303732703100243107 := by
  apply compressed_certificate (g := 5) [(2,1),(3,1),(11701,1),(99183883609707151,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_99183883609707151
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_10920513604018498900801 : Nat.Prime 10920513604018498900801 := by
  apply compressed_certificate (g := 11) [(2,6),(3,1),(5,2),(53,1),(42926547185607307,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_42926547185607307
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_161570233917996756046751 : Nat.Prime 161570233917996756046751 := by
  apply compressed_certificate (g := 7) [(2,1),(5,3),(113,1),(137,1),(2503,1),(971851,1),(17161759,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_971851
    · exact prime_17161759
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_252859540275487731718277 : Nat.Prime 252859540275487731718277 := by
  apply compressed_certificate (g := 2) [(2,2),(97,1),(430139,1),(1515091275310643,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_430139
    · exact prime_1515091275310643
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1425343275103126327372769 : Nat.Prime 1425343275103126327372769 := by
  apply compressed_certificate (g := 3) [(2,5),(17,1),(43,1),(277,1),(219974503780354777,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_219974503780354777
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_291280009243618888211558641 : Nat.Prime 291280009243618888211558641 := by
  apply compressed_certificate (g := 17) [(2,4),(3,1),(5,1),(23,1),(89,1),(353,1),(397,1),(683,1),(2113,1),(2931542417,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2931542417
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_692709477974487648734443327 : Nat.Prime 692709477974487648734443327 := by
  apply compressed_certificate (g := 3) [(2,1),(3,2),(715219449257,1),(53807065687951,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_715219449257
    · exact prime_53807065687951
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_406716369713635222935883841065321 : Nat.Prime 406716369713635222935883841065321 := by
  apply compressed_certificate (g := 14) [(2,3),(3,1),(5,1),(29,1),(37,1),(41,1),(151,1),(3739,1),(16823,1),(8111309451846641,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_16823
    · exact prime_8111309451846641
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_4015437153292634231779389251064917 : Nat.Prime 4015437153292634231779389251064917 := by
  apply compressed_certificate (g := 2) [(2,2),(11,1),(23,1),(3061,1),(10802801697427,1),(119992081455319,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_10802801697427
    · exact prime_119992081455319
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_163603443575307332430047071855052284747907 : Nat.Prime 163603443575307332430047071855052284747907 := by
  apply compressed_certificate (g := 2) [(2,1),(2819,1),(71347,1),(406716369713635222935883841065321,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_71347
    · exact prime_406716369713635222935883841065321
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_275509565477848842604777623828011666349761 : Nat.Prime 275509565477848842604777623828011666349761 := by
  apply compressed_certificate (g := 3) [(2,6),(5,1),(11,1),(9767,1),(1150846739177,1),(6963303732703100243107,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1150846739177
    · exact prime_6963303732703100243107
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_14767689550320172808742174828062347720350769 : Nat.Prime 14767689550320172808742174828062347720350769 := by
  apply compressed_certificate (g := 7) [(2,4),(3,1),(83,1),(10909,1),(490520489,1),(692709477974487648734443327,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_490520489
    · exact prime_692709477974487648734443327
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_20988936657440586486151264256610222593863921 : Nat.Prime 20988936657440586486151264256610222593863921 := by
  apply compressed_certificate (g := 17) [(2,4),(3,3),(5,1),(7,1),(13,1),(19,1),(37,1),(73,1),(97,1),(109,1),(241,1),(257,1),(433,1),(577,1),(673,1),(38737,1),(487824887233,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_38737
    · exact prime_487824887233
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_302231429220543108236732017630881391885393600268795969 : Nat.Prime 302231429220543108236732017630881391885393600268795969 := by
  apply compressed_certificate (g := 3) [(2,6),(79,1),(2491255997,1),(148509025641134149,1),(161570233917996756046751,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2491255997
    · exact prime_148509025641134149
    · exact prime_161570233917996756046751
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_6152896135288560374679945371974689688835168151742564408104565373600581564260451457 : Nat.Prime 6152896135288560374679945371974689688835168151742564408104565373600581564260451457 := by
  apply compressed_certificate (g := 3) [(2,7),(17,1),(37,1),(252859540275487731718277,1),(302231429220543108236732017630881391885393600268795969,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_252859540275487731718277
    · exact prime_302231429220543108236732017630881391885393600268795969
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_33770734168253651800370989375796994825389296318018601048482005531172856260013942500368975908606689 : Nat.Prime 33770734168253651800370989375796994825389296318018601048482005531172856260013942500368975908606689 := by
  apply compressed_certificate (g := 7) [(2,5),(3,1),(43,1),(117085139,1),(106358882131,1),(4015437153292634231779389251064917,1),(163603443575307332430047071855052284747907,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_117085139
    · exact prime_106358882131
    · exact prime_4015437153292634231779389251064917
    · exact prime_163603443575307332430047071855052284747907
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 : Nat.Prime 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 := by
  apply compressed_certificate (g := 29) [(2,4),(3,1),(5,1),(23,1),(89,1),(257,1),(353,1),(397,1),(683,1),(2113,1),(65537,1),(229153,1),(5304641,1),(119782433,1),(2931542417,1),(43872038849,1),(275509565477848842604777623828011666349761,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_65537
    · exact prime_229153
    · exact prime_5304641
    · exact prime_119782433
    · exact prime_2931542417
    · exact prime_43872038849
    · exact prime_275509565477848842604777623828011666349761
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 : Nat.Prime 15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 := by
  apply compressed_certificate (g := 37) [(2,4),(3,1),(5,1),(149,1),(223,1),(257,1),(593,1),(1777,1),(80513,1),(25781083,1),(184481113,1),(231769777,1),(616318177,1),(20988936657440586486151264256610222593863921,1),(6152896135288560374679945371974689688835168151742564408104565373600581564260451457,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_80513
    · exact prime_25781083
    · exact prime_184481113
    · exact prime_231769777
    · exact prime_616318177
    · exact prime_20988936657440586486151264256610222593863921
    · exact prime_6152896135288560374679945371974689688835168151742564408104565373600581564260451457
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1208670933260196118391771572352970741165059697339883699333244692800719704571939527140088818078489993388553071887908597820087185719251793167079001555756406445302211321490910983040363914955037389078881721446641 : Nat.Prime 1208670933260196118391771572352970741165059697339883699333244692800719704571939527140088818078489993388553071887908597820087185719251793167079001555756406445302211321490910983040363914955037389078881721446641 := by
  apply compressed_certificate (g := 31) [(2,4),(3,1),(5,1),(173,1),(257,1),(431,1),(4129,1),(9719,1),(101653,1),(500177,1),(2099863,1),(3855260977,1),(1759217765581,1),(2932031007403,1),(64082150767423457,1),(1425343275103126327372769,1),(33770734168253651800370989375796994825389296318018601048482005531172856260013942500368975908606689,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_101653
    · exact prime_500177
    · exact prime_2099863
    · exact prime_3855260977
    · exact prime_1759217765581
    · exact prime_2932031007403
    · exact prime_64082150767423457
    · exact prime_1425343275103126327372769
    · exact prime_33770734168253651800370989375796994825389296318018601048482005531172856260013942500368975908606689
  · decide +kernel
  · decide +kernel



set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_17183 : Nat.Prime 17183 := by
  apply compressed_certificate (g := 5) [(2,1),(11,2),(71,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_17443 : Nat.Prime 17443 := by
  apply compressed_certificate (g := 2) [(2,1),(3,3),(17,1),(19,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_17449 : Nat.Prime 17449 := by
  apply compressed_certificate (g := 14) [(2,3),(3,1),(727,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_22133 : Nat.Prime 22133 := by
  apply compressed_certificate (g := 2) [(2,2),(11,1),(503,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_23633 : Nat.Prime 23633 := by
  apply compressed_certificate (g := 5) [(2,4),(7,1),(211,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_23827 : Nat.Prime 23827 := by
  apply compressed_certificate (g := 2) [(2,1),(3,1),(11,1),(19,2)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_23833 : Nat.Prime 23833 := by
  apply compressed_certificate (g := 5) [(2,3),(3,2),(331,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_24943 : Nat.Prime 24943 := by
  apply compressed_certificate (g := 5) [(2,1),(3,1),(4157,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_26317 : Nat.Prime 26317 := by
  apply compressed_certificate (g := 6) [(2,2),(3,2),(17,1),(43,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_27031 : Nat.Prime 27031 := by
  apply compressed_certificate (g := 6) [(2,1),(3,1),(5,1),(17,1),(53,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_28001 : Nat.Prime 28001 := by
  apply compressed_certificate (g := 3) [(2,5),(5,3),(7,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_31643 : Nat.Prime 31643 := by
  apply compressed_certificate (g := 2) [(2,1),(13,1),(1217,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_33053 : Nat.Prime 33053 := by
  apply compressed_certificate (g := 2) [(2,2),(8263,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_34367 : Nat.Prime 34367 := by
  apply compressed_certificate (g := 5) [(2,1),(17183,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · norm_num
    · exact prime_17183
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_43441 : Nat.Prime 43441 := by
  apply compressed_certificate (g := 11) [(2,4),(3,1),(5,1),(181,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_43691 : Nat.Prime 43691 := by
  apply compressed_certificate (g := 6) [(2,1),(5,1),(17,1),(257,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_44267 : Nat.Prime 44267 := by
  apply compressed_certificate (g := 2) [(2,1),(22133,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · norm_num
    · exact prime_22133
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_46307 : Nat.Prime 46307 := by
  apply compressed_certificate (g := 2) [(2,1),(13,2),(137,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_47777 : Nat.Prime 47777 := by
  apply compressed_certificate (g := 3) [(2,5),(1493,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_48341 : Nat.Prime 48341 := by
  apply compressed_certificate (g := 3) [(2,2),(5,1),(2417,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_60889 : Nat.Prime 60889 := by
  apply compressed_certificate (g := 21) [(2,3),(3,1),(43,1),(59,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_61681 : Nat.Prime 61681 := by
  apply compressed_certificate (g := 29) [(2,4),(3,1),(5,1),(257,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_72251 : Nat.Prime 72251 := by
  apply compressed_certificate (g := 7) [(2,1),(5,3),(17,2)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_76511 : Nat.Prime 76511 := by
  apply compressed_certificate (g := 7) [(2,1),(5,1),(7,1),(1093,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_77359 : Nat.Prime 77359 := by
  apply compressed_certificate (g := 3) [(2,1),(3,1),(12893,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_87931 : Nat.Prime 87931 := by
  apply compressed_certificate (g := 10) [(2,1),(3,2),(5,1),(977,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_96001 : Nat.Prime 96001 := by
  apply compressed_certificate (g := 7) [(2,8),(3,1),(5,3)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_98213 : Nat.Prime 98213 := by
  apply compressed_certificate (g := 2) [(2,2),(43,1),(571,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_100799 : Nat.Prime 100799 := by
  apply compressed_certificate (g := 17) [(2,1),(101,1),(499,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_115903 : Nat.Prime 115903 := by
  apply compressed_certificate (g := 3) [(2,1),(3,2),(47,1),(137,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_117709 : Nat.Prime 117709 := by
  apply compressed_certificate (g := 2) [(2,2),(3,1),(17,1),(577,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_121369 : Nat.Prime 121369 := by
  apply compressed_certificate (g := 7) [(2,3),(3,1),(13,1),(389,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_123931 : Nat.Prime 123931 := by
  apply compressed_certificate (g := 3) [(2,1),(3,6),(5,1),(17,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_131071 : Nat.Prime 131071 := by
  apply compressed_certificate (g := 3) [(2,1),(3,1),(5,1),(17,1),(257,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_137737 : Nat.Prime 137737 := by
  apply compressed_certificate (g := 5) [(2,3),(3,2),(1913,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_150769 : Nat.Prime 150769 := by
  apply compressed_certificate (g := 13) [(2,4),(3,3),(349,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_155569 : Nat.Prime 155569 := by
  apply compressed_certificate (g := 13) [(2,4),(3,1),(7,1),(463,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_170353 : Nat.Prime 170353 := by
  apply compressed_certificate (g := 5) [(2,4),(3,2),(7,1),(13,2)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_176417 : Nat.Prime 176417 := by
  apply compressed_certificate (g := 3) [(2,5),(37,1),(149,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_180361 : Nat.Prime 180361 := by
  apply compressed_certificate (g := 21) [(2,3),(3,3),(5,1),(167,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_184711 : Nat.Prime 184711 := by
  apply compressed_certificate (g := 3) [(2,1),(3,1),(5,1),(47,1),(131,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_187507 : Nat.Prime 187507 := by
  apply compressed_certificate (g := 3) [(2,1),(3,2),(11,1),(947,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_216173 : Nat.Prime 216173 := by
  apply compressed_certificate (g := 2) [(2,2),(11,1),(17,3)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_243367 : Nat.Prime 243367 := by
  apply compressed_certificate (g := 3) [(2,1),(3,1),(47,1),(863,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_268501 : Nat.Prime 268501 := by
  apply compressed_certificate (g := 6) [(2,2),(3,1),(5,3),(179,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_340801 : Nat.Prime 340801 := by
  apply compressed_certificate (g := 11) [(2,6),(3,1),(5,2),(71,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_348937 : Nat.Prime 348937 := by
  apply compressed_certificate (g := 5) [(2,3),(3,1),(7,1),(31,1),(67,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_354689 : Nat.Prime 354689 := by
  apply compressed_certificate (g := 3) [(2,7),(17,1),(163,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_371851 : Nat.Prime 371851 := by
  apply compressed_certificate (g := 7) [(2,1),(3,1),(5,2),(37,1),(67,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_406247 : Nat.Prime 406247 := by
  apply compressed_certificate (g := 5) [(2,1),(229,1),(887,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_419527 : Nat.Prime 419527 := by
  apply compressed_certificate (g := 5) [(2,1),(3,3),(17,1),(457,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_433507 : Nat.Prime 433507 := by
  apply compressed_certificate (g := 2) [(2,1),(3,1),(72251,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_72251
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_470837 : Nat.Prime 470837 := by
  apply compressed_certificate (g := 2) [(2,2),(117709,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · norm_num
    · exact prime_117709
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_504337 : Nat.Prime 504337 := by
  apply compressed_certificate (g := 5) [(2,4),(3,1),(7,1),(19,1),(79,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_591181 : Nat.Prime 591181 := by
  apply compressed_certificate (g := 2) [(2,2),(3,1),(5,1),(59,1),(167,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_622277 : Nat.Prime 622277 := by
  apply compressed_certificate (g := 2) [(2,2),(155569,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · norm_num
    · exact prime_155569
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_644801 : Nat.Prime 644801 := by
  apply compressed_certificate (g := 3) [(2,6),(5,2),(13,1),(31,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_842887 : Nat.Prime 842887 := by
  apply compressed_certificate (g := 3) [(2,1),(3,4),(11,2),(43,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_994769 : Nat.Prime 994769 := by
  apply compressed_certificate (g := 3) [(2,4),(79,1),(787,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1028149 : Nat.Prime 1028149 := by
  apply compressed_certificate (g := 2) [(2,2),(3,1),(11,1),(7789,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1074001 : Nat.Prime 1074001 := by
  apply compressed_certificate (g := 7) [(2,4),(3,1),(5,3),(179,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1177637 : Nat.Prime 1177637 := by
  apply compressed_certificate (g := 2) [(2,2),(37,1),(73,1),(109,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1205951 : Nat.Prime 1205951 := by
  apply compressed_certificate (g := 13) [(2,1),(5,2),(89,1),(271,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1603673 : Nat.Prime 1603673 := by
  apply compressed_certificate (g := 5) [(2,3),(7,2),(4091,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1790539 : Nat.Prime 1790539 := by
  apply compressed_certificate (g := 7) [(2,1),(3,1),(107,1),(2789,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1923169 : Nat.Prime 1923169 := by
  apply compressed_certificate (g := 7) [(2,5),(3,1),(13,1),(23,1),(67,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1934483 : Nat.Prime 1934483 := by
  apply compressed_certificate (g := 2) [(2,1),(11,1),(87931,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_87931
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2020001 : Nat.Prime 2020001 := by
  apply compressed_certificate (g := 3) [(2,5),(5,4),(101,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2582029 : Nat.Prime 2582029 := by
  apply compressed_certificate (g := 6) [(2,2),(3,2),(17,1),(4219,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2787601 : Nat.Prime 2787601 := by
  apply compressed_certificate (g := 7) [(2,4),(3,1),(5,2),(23,1),(101,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_3411721 : Nat.Prime 3411721 := by
  apply compressed_certificate (g := 21) [(2,3),(3,8),(5,1),(13,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_3775501 : Nat.Prime 3775501 := by
  apply compressed_certificate (g := 10) [(2,2),(3,2),(5,3),(839,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_4260133 : Nat.Prime 4260133 := by
  apply compressed_certificate (g := 5) [(2,2),(3,2),(17,1),(6961,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_4988699 : Nat.Prime 4988699 := by
  apply compressed_certificate (g := 2) [(2,1),(11,1),(13,1),(17443,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_17443
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_6700417 : Nat.Prime 6700417 := by
  apply compressed_certificate (g := 5) [(2,7),(3,1),(17449,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_17449
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_8475067 : Nat.Prime 8475067 := by
  apply compressed_certificate (g := 2) [(2,1),(3,2),(470837,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_470837
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_8583937 : Nat.Prime 8583937 := by
  apply compressed_certificate (g := 7) [(2,8),(3,1),(11177,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_11249177 : Nat.Prime 11249177 := by
  apply compressed_certificate (g := 3) [(2,3),(59,1),(23833,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_23833
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_12729539 : Nat.Prime 12729539 := by
  apply compressed_certificate (g := 2) [(2,1),(661,1),(9629,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_12896021 : Nat.Prime 12896021 := by
  apply compressed_certificate (g := 2) [(2,2),(5,1),(644801,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_644801
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_14267419 : Nat.Prime 14267419 := by
  apply compressed_certificate (g := 2) [(2,1),(3,1),(11,1),(216173,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_216173
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_14928377 : Nat.Prime 14928377 := by
  apply compressed_certificate (g := 3) [(2,3),(19,1),(98213,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_98213
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_19192897 : Nat.Prime 19192897 := by
  apply compressed_certificate (g := 15) [(2,6),(3,3),(29,1),(383,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_22253377 : Nat.Prime 22253377 := by
  apply compressed_certificate (g := 5) [(2,6),(3,1),(115903,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_115903
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_22366891 : Nat.Prime 22366891 := by
  apply compressed_certificate (g := 3) [(2,1),(3,2),(5,1),(7,1),(13,1),(2731,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_22624001 : Nat.Prime 22624001 := by
  apply compressed_certificate (g := 3) [(2,8),(5,3),(7,1),(101,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_22851329 : Nat.Prime 22851329 := by
  apply compressed_certificate (g := 3) [(2,8),(23,1),(3881,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_34156781 : Nat.Prime 34156781 := by
  apply compressed_certificate (g := 3) [(2,2),(5,1),(7,1),(29,1),(47,1),(179,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_36558773 : Nat.Prime 36558773 := by
  apply compressed_certificate (g := 2) [(2,2),(17,1),(43,1),(12503,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_40932193 : Nat.Prime 40932193 := by
  apply compressed_certificate (g := 5) [(2,5),(3,1),(7,1),(17,1),(3583,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_46239731 : Nat.Prime 46239731 := by
  apply compressed_certificate (g := 6) [(2,1),(5,1),(19,1),(243367,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_243367
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_62770849 : Nat.Prime 62770849 := by
  apply compressed_certificate (g := 13) [(2,5),(3,1),(7,1),(29,1),(3221,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_70247461 : Nat.Prime 70247461 := by
  apply compressed_certificate (g := 2) [(2,2),(3,1),(5,1),(37,1),(31643,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_31643
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_72778369 : Nat.Prime 72778369 := by
  apply compressed_certificate (g := 7) [(2,7),(3,1),(13,1),(61,1),(239,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_180970973 : Nat.Prime 180970973 := by
  apply compressed_certificate (g := 2) [(2,2),(7,1),(13,1),(19,1),(137,1),(191,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_183619517 : Nat.Prime 183619517 := by
  apply compressed_certificate (g := 2) [(2,2),(17,1),(61,1),(44267,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_44267
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_202029703 : Nat.Prime 202029703 := by
  apply compressed_certificate (g := 3) [(2,1),(3,1),(7,1),(79,1),(60889,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_60889
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_229668251 : Nat.Prime 229668251 := by
  apply compressed_certificate (g := 7) [(2,1),(5,3),(7,1),(37,1),(3547,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_318194713 : Nat.Prime 318194713 := by
  apply compressed_certificate (g := 10) [(2,3),(3,2),(11,1),(17,1),(23633,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_23633
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_916978591 : Nat.Prime 916978591 := by
  apply compressed_certificate (g := 11) [(2,1),(3,3),(5,1),(11,1),(59,1),(5233,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1303841543 : Nat.Prime 1303841543 := by
  apply compressed_certificate (g := 5) [(2,1),(337,1),(1934483,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1934483
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1326700741 : Nat.Prime 1326700741 := by
  apply compressed_certificate (g := 13) [(2,2),(3,1),(5,1),(17,2),(76511,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_76511
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_3173389601 : Nat.Prime 3173389601 := by
  apply compressed_certificate (g := 6) [(2,5),(5,2),(571,1),(6947,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_3249797293 : Nat.Prime 3249797293 := by
  apply compressed_certificate (g := 2) [(2,2),(3,2),(7,1),(12896021,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_12896021
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_4204230617 : Nat.Prime 4204230617 := by
  apply compressed_certificate (g := 3) [(2,3),(421,1),(809,1),(1543,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_4852463129 : Nat.Prime 4852463129 := by
  apply compressed_certificate (g := 3) [(2,3),(193,1),(271,1),(11597,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_12752487613 : Nat.Prime 12752487613 := by
  apply compressed_certificate (g := 2) [(2,2),(3,3),(67,1),(947,1),(1861,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_26159806891 : Nat.Prime 26159806891 := by
  apply compressed_certificate (g := 3) [(2,1),(3,2),(5,1),(7,2),(17,1),(348937,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_348937
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_48980415881 : Nat.Prime 48980415881 := by
  apply compressed_certificate (g := 7) [(2,3),(5,1),(11,1),(631,1),(176417,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_176417
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_75676151107 : Nat.Prime 75676151107 := by
  apply compressed_certificate (g := 3) [(2,1),(3,2),(4204230617,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_4204230617
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_125180975503 : Nat.Prime 125180975503 := by
  apply compressed_certificate (g := 3) [(2,1),(3,4),(11,1),(70247461,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_70247461
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_224561296787 : Nat.Prime 224561296787 := by
  apply compressed_certificate (g := 2) [(2,1),(71,1),(317,1),(4988699,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4988699
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_269089806001 : Nat.Prime 269089806001 := by
  apply compressed_certificate (g := 37) [(2,4),(3,1),(5,3),(41,1),(107,1),(10223,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_275192035619 : Nat.Prime 275192035619 := by
  apply compressed_certificate (g := 2) [(2,1),(47,1),(191,1),(331,1),(46307,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_46307
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_286297736737 : Nat.Prime 286297736737 := by
  apply compressed_certificate (g := 7) [(2,5),(3,1),(11,1),(79,2),(43441,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_43441
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_500723902013 : Nat.Prime 500723902013 := by
  apply compressed_certificate (g := 2) [(2,2),(125180975503,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · norm_num
    · exact prime_125180975503
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1113491139767 : Nat.Prime 1113491139767 := by
  apply compressed_certificate (g := 5) [(2,1),(79,1),(821,1),(8583937,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_8583937
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1467129352609 : Nat.Prime 1467129352609 := by
  apply compressed_certificate (g := 11) [(2,5),(3,2),(17,1),(67,1),(491,1),(9109,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1481124532001 : Nat.Prime 1481124532001 := by
  apply compressed_certificate (g := 3) [(2,5),(5,3),(2053,1),(180361,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_180361
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1864388056649 : Nat.Prime 1864388056649 := by
  apply compressed_certificate (g := 3) [(2,3),(13,2),(19,1),(173,1),(419527,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_419527
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1920034729213 : Nat.Prime 1920034729213 := by
  apply compressed_certificate (g := 2) [(2,2),(3,1),(2549,1),(62770849,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_62770849
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1983342450029 : Nat.Prime 1983342450029 := by
  apply compressed_certificate (g := 2) [(2,2),(23,1),(1511,1),(14267419,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_14267419
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2879347902817 : Nat.Prime 2879347902817 := by
  apply compressed_certificate (g := 15) [(2,5),(3,1),(7,1),(11,1),(17,1),(19,1),(1205951,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1205951
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_14233598036243 : Nat.Prime 14233598036243 := by
  apply compressed_certificate (g := 2) [(2,1),(13,1),(53,1),(23827,1),(433507,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_23827
    · exact prime_433507
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_18632456228623 : Nat.Prime 18632456228623 := by
  apply compressed_certificate (g := 3) [(2,1),(3,1),(59,1),(1109,1),(1381,1),(34367,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_34367
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_27439122228481 : Nat.Prime 27439122228481 := by
  apply compressed_certificate (g := 7) [(2,8),(3,3),(5,1),(17,1),(79,1),(591181,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_591181
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_51942142483141 : Nat.Prime 51942142483141 := by
  apply compressed_certificate (g := 2) [(2,2),(3,1),(5,1),(7,1),(13,1),(83,1),(2399,1),(47777,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_47777
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_90955997072327 : Nat.Prime 90955997072327 := by
  apply compressed_certificate (g := 5) [(2,1),(23,1),(1028149,1),(1923169,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1028149
    · exact prime_1923169
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_737539985835313 : Nat.Prime 737539985835313 := by
  apply compressed_certificate (g := 5) [(2,4),(3,1),(11,1),(17,1),(1777,1),(46239731,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_46239731
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_800502326409847 : Nat.Prime 800502326409847 := by
  apply compressed_certificate (g := 3) [(2,1),(3,1),(41,1),(43,1),(75676151107,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_75676151107
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1286423268572711 : Nat.Prime 1286423268572711 := by
  apply compressed_certificate (g := 11) [(2,1),(5,1),(67,1),(1920034729213,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1920034729213
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_8447100712364371 : Nat.Prime 8447100712364371 := by
  apply compressed_certificate (g := 2) [(2,1),(3,1),(5,1),(7,1),(1177637,1),(34156781,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1177637
    · exact prime_34156781
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_12458723489217613 : Nat.Prime 12458723489217613 := by
  apply compressed_certificate (g := 5) [(2,2),(3,4),(17,1),(2897,1),(10093,1),(77359,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_77359
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_22625271329336833 : Nat.Prime 22625271329336833 := by
  apply compressed_certificate (g := 5) [(2,9),(3,1),(13,1),(31,1),(263,1),(1009,1),(137737,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_137737
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_41113485425223749 : Nat.Prime 41113485425223749 := by
  apply compressed_certificate (g := 2) [(2,2),(37,1),(149,1),(1864388056649,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1864388056649
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_84471007123643711 : Nat.Prime 84471007123643711 := by
  apply compressed_certificate (g := 14) [(2,1),(5,1),(8447100712364371,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_8447100712364371
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_168942014247287423 : Nat.Prime 168942014247287423 := by
  apply compressed_certificate (g := 5) [(2,1),(84471007123643711,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · norm_num
    · exact prime_84471007123643711
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_238495197879143209 : Nat.Prime 238495197879143209 := by
  apply compressed_certificate (g := 19) [(2,3),(3,6),(17,1),(33053,1),(72778369,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_33053
    · exact prime_72778369
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_432120791096026381 : Nat.Prime 432120791096026381 := by
  apply compressed_certificate (g := 2) [(2,2),(3,2),(5,1),(17,1),(127,1),(419,1),(14153,1),(187507,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_187507
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1869533805437661607 : Nat.Prime 1869533805437661607 := by
  apply compressed_certificate (g := 3) [(2,1),(3,1),(622277,1),(500723902013,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_622277
    · exact prime_500723902013
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_4710883168879506001 : Nat.Prime 4710883168879506001 := by
  apply compressed_certificate (g := 19) [(2,4),(3,2),(5,3),(41,2),(184711,1),(842887,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_184711
    · exact prime_842887
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_18446744069414584321 : Nat.Prime 18446744069414584321 := by
  apply compressed_certificate (g := 7) [(2,32),(3,1),(5,1),(17,1),(257,1),(65537,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_65537
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_47970133603445383501 : Nat.Prime 47970133603445383501 := by
  apply compressed_certificate (g := 6) [(2,2),(3,1),(5,3),(19,1),(89,1),(1483,1),(12752487613,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_12752487613
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_59105668059197932127 : Nat.Prime 59105668059197932127 := by
  apply compressed_certificate (g := 5) [(2,1),(29,1),(37,1),(8475067,1),(3249797293,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_8475067
    · exact prime_3249797293
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_64174511176018260947 : Nat.Prime 64174511176018260947 := by
  apply compressed_certificate (g := 2) [(2,1),(24943,1),(1286423268572711,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · exact prime_24943
    · exact prime_1286423268572711
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_75233667462026213617 : Nat.Prime 75233667462026213617 := by
  apply compressed_certificate (g := 5) [(2,4),(3,1),(7,1),(83,1),(9803,1),(275192035619,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_275192035619
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_94291866932171243501 : Nat.Prime 94291866932171243501 := by
  apply compressed_certificate (g := 3) [(2,2),(5,3),(11,1),(557,1),(1603673,1),(19192897,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1603673
    · exact prime_19192897
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_243039394706896008911 : Nat.Prime 243039394706896008911 := by
  apply compressed_certificate (g := 7) [(2,1),(5,1),(13,1),(1869533805437661607,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1869533805437661607
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_381364611866507317969 : Nat.Prime 381364611866507317969 := by
  apply compressed_certificate (g := 11) [(2,4),(3,2),(79,1),(36558773,1),(916978591,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_36558773
    · exact prime_916978591
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2567116593690176996441 : Nat.Prime 2567116593690176996441 := by
  apply compressed_certificate (g := 6) [(2,3),(5,1),(7,1),(100799,1),(90955997072327,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_100799
    · exact prime_90955997072327
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_5519485418336288303251 : Nat.Prime 5519485418336288303251 := by
  apply compressed_certificate (g := 3) [(2,1),(3,1),(5,3),(179,1),(41113485425223749,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_41113485425223749
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_9069145208822883441487 : Nat.Prime 9069145208822883441487 := by
  apply compressed_certificate (g := 5) [(2,1),(3,1),(23,1),(389,1),(168942014247287423,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_168942014247287423
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_13076104954312123998277 : Nat.Prime 13076104954312123998277 := by
  apply compressed_certificate (g := 2) [(2,2),(3,1),(4852463129,1),(224561296787,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_4852463129
    · exact prime_224561296787
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_201487636602438195784363 : Nat.Prime 201487636602438195784363 := by
  apply compressed_certificate (g := 3) [(2,1),(3,1),(7,1),(79,1),(2731,1),(8191,1),(121369,1),(22366891,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_121369
    · exact prime_22366891
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_604462909806215075725313 : Nat.Prime 604462909806215075725313 := by
  apply compressed_certificate (g := 3) [(2,40),(7,1),(79,1),(8191,1),(121369,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_121369
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_33202453557274884104344751 : Nat.Prime 33202453557274884104344751 := by
  apply compressed_certificate (g := 17) [(2,1),(5,3),(14983,1),(180970973,1),(48980415881,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_180970973
    · exact prime_48980415881
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_75582488424179347083438319 : Nat.Prime 75582488424179347083438319 := by
  apply compressed_certificate (g := 6) [(2,1),(3,2),(17,1),(67,1),(853,1),(5399,1),(800502326409847,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_800502326409847
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_21034716362691221244732364781 : Nat.Prime 21034716362691221244732364781 := by
  apply compressed_certificate (g := 3) [(2,2),(5,1),(23,1),(907,1),(8719,1),(406247,1),(14233598036243,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_406247
    · exact prime_14233598036243
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2973952464167943375245794685394763 : Nat.Prime 2973952464167943375245794685394763 := by
  apply compressed_certificate (g := 2) [(2,1),(3,1),(14928377,1),(33202453557274884104344751,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_14928377
    · exact prime_33202453557274884104344751
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_22267324975555118037241283257146989 : Nat.Prime 22267324975555118037241283257146989 := by
  apply compressed_certificate (g := 2) [(2,2),(170353,1),(12729539,1),(2567116593690176996441,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · exact prime_170353
    · exact prime_12729539
    · exact prime_2567116593690176996441
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_130106157326452186912370564274107987 : Nat.Prime 130106157326452186912370564274107987 := by
  apply compressed_certificate (g := 2) [(2,1),(31,1),(67,1),(1489,1),(21034716362691221244732364781,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_21034716362691221244732364781
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_267207899706661416446895399085763869 : Nat.Prime 267207899706661416446895399085763869 := by
  apply compressed_certificate (g := 2) [(2,2),(3,1),(22267324975555118037241283257146989,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_22267324975555118037241283257146989
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_3457985087701649672129542329150878771058091627 : Nat.Prime 3457985087701649672129542329150878771058091627 := by
  apply compressed_certificate (g := 2) [(2,1),(3,5),(13,1),(59,1),(149,1),(233,1),(267207899706661416446895399085763869,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_267207899706661416446895399085763869
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_66189877376416536910469571972801055096366238040551 : Nat.Prime 66189877376416536910469571972801055096366238040551 := by
  apply compressed_certificate (g := 7) [(2,1),(5,2),(31,1),(3967,1),(22851329,1),(51942142483141,1),(9069145208822883441487,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_22851329
    · exact prime_51942142483141
    · exact prime_9069145208822883441487
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_463840287723948480420768289862982274834648178479273 : Nat.Prime 463840287723948480420768289862982274834648178479273 := by
  apply compressed_certificate (g := 7) [(2,3),(3,6),(23,1),(3457985087701649672129542329150878771058091627,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3457985087701649672129542329150878771058091627
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_59172164645028610815834244303800378546656478925516031549 : Nat.Prime 59172164645028610815834244303800378546656478925516031549 := by
  apply compressed_certificate (g := 2) [(2,2),(163,1),(27031,1),(183619517,1),(75233667462026213617,1),(243039394706896008911,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_27031
    · exact prime_183619517
    · exact prime_75233667462026213617
    · exact prime_243039394706896008911
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_471211668918301561515489208246219513333426679953187468148445645729 : Nat.Prime 471211668918301561515489208246219513333426679953187468148445645729 := by
  apply compressed_certificate (g := 21) [(2,5),(3,2),(11,1),(79,1),(2267,1),(1790539,1),(463840287723948480420768289862982274834648178479273,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1790539
    · exact prime_463840287723948480420768289862982274834648178479273
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_15652605325219818652993083172107461429783643502979960839389487552451781198261880337 : Nat.Prime 15652605325219818652993083172107461429783643502979960839389487552451781198261880337 := by
  apply compressed_certificate (g := 3) [(2,4),(71,1),(79,1),(48341,1),(432120791096026381,1),(64174511176018260947,1),(130106157326452186912370564274107987,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_48341
    · exact prime_432120791096026381
    · exact prime_64174511176018260947
    · exact prime_130106157326452186912370564274107987
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_8877945148742945001146041439025147034098690503591013177336356694416517527310181938001 : Nat.Prime 8877945148742945001146041439025147034098690503591013177336356694416517527310181938001 := by
  apply compressed_certificate (g := 7) [(2,4),(3,2),(5,3),(23,1),(5701,1),(3411721,1),(18632456228623,1),(59172164645028610815834244303800378546656478925516031549,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3411721
    · exact prime_18632456228623
    · exact prime_59172164645028610815834244303800378546656478925516031549
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789 : Nat.Prime 285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789 := by
  apply compressed_certificate (g := 2) [(2,2),(3,2),(3583,1),(11249177,1),(2973952464167943375245794685394763,1),(66189877376416536910469571972801055096366238040551,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_11249177
    · exact prime_2973952464167943375245794685394763
    · exact prime_66189877376416536910469571972801055096366238040551
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977 : Nat.Prime 514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977 := by
  apply compressed_certificate (g := 10) [(2,6),(3,1),(7,1),(13,1),(79,1),(1303841543,1),(285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1303841543
    · exact prime_285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 : Nat.Prime 39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 := by
  apply compressed_certificate (g := 59) [(2,12),(3,2),(5,1),(7,1),(13,1),(17,1),(97,1),(193,1),(241,1),(257,1),(641,1),(673,1),(65537,1),(6700417,1),(22253377,1),(1983342450029,1),(18446744069414584321,1),(59105668059197932127,1),(13076104954312123998277,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_65537
    · exact prime_6700417
    · exact prime_22253377
    · exact prime_1983342450029
    · exact prime_18446744069414584321
    · exact prime_59105668059197932127
    · exact prime_13076104954312123998277
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001 : Nat.Prime 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001 := by
  apply compressed_certificate (g := 59) [(2,4),(3,1),(5,4),(11,1),(31,1),(41,1),(101,1),(251,1),(401,1),(601,1),(1801,1),(4001,1),(4051,1),(7001,1),(8101,1),(28001,1),(61681,1),(96001,1),(268501,1),(340801,1),(1074001,1),(2020001,1),(2787601,1),(3775501,1),(22624001,1),(229668251,1),(3173389601,1),(269089806001,1),(1481124532001,1),(4710883168879506001,1),(47970133603445383501,1),(94291866932171243501,1),(5519485418336288303251,1),(8877945148742945001146041439025147034098690503591013177336356694416517527310181938001,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_28001
    · exact prime_61681
    · exact prime_96001
    · exact prime_268501
    · exact prime_340801
    · exact prime_1074001
    · exact prime_2020001
    · exact prime_2787601
    · exact prime_3775501
    · exact prime_22624001
    · exact prime_229668251
    · exact prime_3173389601
    · exact prime_269089806001
    · exact prime_1481124532001
    · exact prime_4710883168879506001
    · exact prime_47970133603445383501
    · exact prime_94291866932171243501
    · exact prime_5519485418336288303251
    · exact prime_8877945148742945001146041439025147034098690503591013177336356694416517527310181938001
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 : Nat.Prime 271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 := by
  apply compressed_certificate (g := 11) [(2,4),(3,3),(5,1),(7,1),(13,1),(17,1),(19,1),(37,1),(73,1),(103,1),(109,1),(137,1),(241,1),(307,1),(409,1),(433,1),(613,1),(919,1),(953,1),(2143,1),(2857,1),(3061,1),(6529,1),(8161,1),(11119,1),(13669,1),(26317,1),(38737,1),(43691,1),(123931,1),(131071,1),(354689,1),(2582029,1),(4260133,1),(40932193,1),(318194713,1),(1326700741,1),(26159806891,1),(1467129352609,1),(2879347902817,1),(27439122228481,1),(737539985835313,1),(12458723489217613,1),(238495197879143209,1),(75582488424179347083438319,1),(39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_26317
    · exact prime_38737
    · exact prime_43691
    · exact prime_123931
    · exact prime_131071
    · exact prime_354689
    · exact prime_2582029
    · exact prime_4260133
    · exact prime_40932193
    · exact prime_318194713
    · exact prime_1326700741
    · exact prime_26159806891
    · exact prime_1467129352609
    · exact prime_2879347902817
    · exact prime_27439122228481
    · exact prime_737539985835313
    · exact prime_12458723489217613
    · exact prime_238495197879143209
    · exact prime_75582488424179347083438319
    · exact prime_39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 : Nat.Prime 298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 := by
  apply compressed_certificate (g := 11) [(2,4),(3,1),(5,1),(257,1),(317,1),(2687,1),(504337,1),(994769,1),(202029703,1),(286297736737,1),(1113491139767,1),(381364611866507317969,1),(201487636602438195784363,1),(604462909806215075725313,1),(471211668918301561515489208246219513333426679953187468148445645729,1),(15652605325219818652993083172107461429783643502979960839389487552451781198261880337,1),(514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_504337
    · exact prime_994769
    · exact prime_202029703
    · exact prime_286297736737
    · exact prime_1113491139767
    · exact prime_381364611866507317969
    · exact prime_201487636602438195784363
    · exact prime_604462909806215075725313
    · exact prime_471211668918301561515489208246219513333426679953187468148445645729
    · exact prime_15652605325219818652993083172107461429783643502979960839389487552451781198261880337
    · exact prime_514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977
  · decide +kernel
  · decide +kernel



set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
/-- The next possible prime divisor of the odd part of the exponent is at least 353.
The witnesses divide 2^(4*r)+1 for each odd prime r in the range.
Each certificate forces a second contribution to the simple factor 3,
either directly or along a chain of successors. Candidate factors come from FactorDB and the Cunningham 2+(4k) table at
https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt . -/
theorem odd_prime_divisor_lower_353 {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (eq : padicValNat 2 n = 4*m) (om : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (present : 5 ∣ n ∨ 11 ∣ n) :
    ∀ r : ℕ, r.Prime → r ∣ m → 353 ≤ r := by
  have mo := Nat.odd_iff.mp om
  have ha : padicValNat 2 n % 8 = 4 := by omega
  obtain ⟨seed,_,step,reject⟩ := arithmetic_context h rep ha h7 present
  have lift {r : ℕ} (hd : r ∣ m) : 2^(4*r)+1 ∣ 2^(padicValNat 2 n)+1 := by
    obtain ⟨u,hu⟩ := hd
    have odd := (Nat.odd_mul.mp (hu ▸ om)).2
    rw [eq,hu, ← Nat.mul_assoc,pow_mul 2 (4*r) u]
    simpa using odd.nat_add_dvd_pow_add_pow (2^(4*r)) 1
  have ban {D : ℕ} (hr : D%3=2)
      (h2 : ¬ 2 ∣ D) (h5 : ¬ 5 ∣ D) (h11 : ¬ 11 ∣ D) (h17 : ¬ 17 ∣ D)
      (all : ∀ q, q.Prime → q ≠ 2 → q ≠ 17 → q ∣ D → q ∣ n) : False := by
    obtain ⟨q,qp,qd,rem⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 D hr
    have q2 : q ≠ 2 := fun e => h2 (e ▸ qd)
    have q17 : q ≠ 17 := fun e => h17 (e ▸ qd)
    exact reject q qp q2 (fun e => h5 (e ▸ qd)) (fun e => h11 (e ▸ qd)) q17
      (all q qp q2 q17 qd) rem
  have negSeed {r D : ℕ} (hd : r ∣ m) (w : D ∣ 2^(4*r)+1)
      (hr : D%3=2) (h2 : ¬2∣D) (h5 : ¬5∣D) (h11 : ¬11∣D) (h17 : ¬17∣D) : False :=
    ban hr h2 h5 h11 h17 (fun _ _ _ _ d => d.trans (w.trans ((lift hd).trans seed)))
  have negChild {p D : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (p17 : p ≠ 17) (pn : p ∣ n)
      (w : D ∣ p+1) (hr : D%3=2) (h2 : ¬2∣D) (h5 : ¬5∣D) (h11 : ¬11∣D) (h17 : ¬17∣D) : False :=
    ban hr h2 h5 h11 h17 (fun q qp q2 q17 d => step q p qp q2 q17 pp p2 p17 pn (d.trans w))
  intro r rp rd
  by_contra! lt
  have small (dv : r ∣ 4849845) : False := by
    have v := Nat.dvd_gcd (rd.trans (eq ▸ dvd_mul_left m 4)) dv
    rw [hc.gcd_eq_one] at v
    exact rp.not_dvd_one v
  have tab : ∀ i : Fin 353, i.val.Prime → ¬ 2 ∣ i.val → (i.val ∣ 4849845 ∨ i.val ∈ ([23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349] : List ℕ)) := by decide +kernel
  have ro := Nat.odd_iff.mp ((Nat.odd_mul.mp (show Odd (r*(m/r)) by rwa [Nat.mul_div_cancel' rd])).1)
  have alt := tab ⟨r,lt⟩ rp (by change ¬ 2 ∣ r; omega)
  change r ∣ 4849845 ∨ r ∈ ([23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349] : List ℕ) at alt
  rcases alt with div | listed
  · exact small div
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have v0 : 291280009243618888211558641 ∣ n := (show 291280009243618888211558641 ∣ 2^(4*23)+1 by decide +kernel).trans ((lift rd).trans seed)
    exact negChild (D := 135667172247150443) prime_291280009243618888211558641 (by decide) (by decide) v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 59393) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 290657) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 20988936657440586486151264256610222593863921 ∣ n := (show 20988936657440586486151264256610222593863921 ∣ 2^(4*37)+1 by decide +kernel).trans ((lift rd).trans seed)
    have v1 := step 11855874553 20988936657440586486151264256610222593863921 prime_11855874553 (by decide) (by decide) prime_20988936657440586486151264256610222593863921 (by decide) (by decide) v0 (by decide)
    have v2 := step 160214521 11855874553 prime_160214521 (by decide) (by decide) prime_11855874553 (by decide) (by decide) v1 (by decide)
    have v3 := step 56533 160214521 prime_56533 (by decide) (by decide) prime_160214521 (by decide) (by decide) v2 (by decide)
    exact negChild (D := 23) prime_56533 (by decide) (by decide) v3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 13121) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 64082150767423457) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 23592342593) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 10920513604018498900801 ∣ n := (show 10920513604018498900801 ∣ 2^(4*53)+1 by decide +kernel).trans ((lift rd).trans seed)
    exact negChild (D := 53819) prime_10920513604018498900801 (by decide) (by decide) v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 1889) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 977) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 75041) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 2273) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 19602880710043505617 ∣ n := (show 19602880710043505617 ∣ 2^(4*73)+1 by decide +kernel).trans ((lift rd).trans seed)
    exact negChild (D := 29) prime_19602880710043505617 (by decide) (by decide) v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 994769) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 14767689550320172808742174828062347720350769 ∣ n := (show 14767689550320172808742174828062347720350769 ∣ 2^(4*83)+1 by decide +kernel).trans ((lift rd).trans seed)
    exact negChild (D := 1362551) prime_14767689550320172808742174828062347720350769 (by decide) (by decide) v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 ∣ n := (show 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 ∣ 2^(4*89)+1 by decide +kernel).trans ((lift rd).trans seed)
    exact negChild (D := 2339) prime_8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 (by decide) (by decide) v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 25507121) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 4126631533969610752526181761) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 40151873) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 4209809) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 598193) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 9041) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 17664039857) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 1271332666556177) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 15164972751718165538717288739219937057169) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 6673 ∣ n := (show 6673 ∣ 2^(4*139)+1 by decide +kernel).trans ((lift rd).trans seed)
    exact negChild (D := 47) (by decide +kernel : Nat.Prime 6673) (by decide) (by decide) v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 ∣ n := (show 15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 ∣ 2^(4*149)+1 by decide +kernel).trans ((lift rd).trans seed)
    exact negChild (D := 83) prime_15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 (by decide) (by decide) v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 2417) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 118528721) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 2609) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 670297921 ∣ n := (show 670297921 ∣ 2^(4*167)+1 by decide +kernel).trans ((lift rd).trans seed)
    have v1 := step 643 670297921 (by decide +kernel : Nat.Prime 643) (by decide) (by decide) prime_670297921 (by decide) (by decide) v0 (by decide)
    exact negChild (D := 23) (by decide +kernel : Nat.Prime 643) (by decide) (by decide) v1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 1208670933260196118391771572352970741165059697339883699333244692800719704571939527140088818078489993388553071887908597820087185719251793167079001555756406445302211321490910983040363914955037389078881721446641 ∣ n := (show 1208670933260196118391771572352970741165059697339883699333244692800719704571939527140088818078489993388553071887908597820087185719251793167079001555756406445302211321490910983040363914955037389078881721446641 ∣ 2^(4*173)+1 by decide +kernel).trans ((lift rd).trans seed)
    exact negChild (D := 64763) prime_1208670933260196118391771572352970741165059697339883699333244692800719704571939527140088818078489993388553071887908597820087185719251793167079001555756406445302211321490910983040363914955037389078881721446641 (by decide) (by decide) v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 22562882829685667659941188646849469227356664645922433) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 2897) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 264476244523458034906978299417485309897059948654792106081) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 43464340002838801 ∣ n := (show 43464340002838801 ∣ 2^(4*193)+1 by decide +kernel).trans ((lift rd).trans seed)
    have v1 := step 701037741981271 43464340002838801 prime_701037741981271 (by decide) (by decide) prime_43464340002838801 (by decide) (by decide) v0 (by decide)
    exact negChild (D := 977) prime_701037741981271 (by decide) (by decide) v1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 72497) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 8214796852906477415899530941807101361) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 91185761) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 1345517777) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 83537) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 9176027840820822557769652003161198049458738352529) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 74561) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 765459043457) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 1602657713) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001 ∣ n := (show 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001 ∣ 2^(4*251)+1 by decide +kernel).trans ((lift rd).trans seed)
    exact negChild (D := 1112148436563513470326135543934819) prime_10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001 (by decide) (by decide) v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 2685107860437307121) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 22625271329336833 ∣ n := (show 22625271329336833 ∣ 2^(4*263)+1 by decide +kernel).trans ((lift rd).trans seed)
    exact negChild (D := 626010495527) prime_22625271329336833 (by decide) (by decide) v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 4037153) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 4337) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 476041121) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 205107521) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 275814838289) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 9377) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 ∣ n := (show 271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 ∣ 2^(4*307)+1 by decide +kernel).trans ((lift rd).trans seed)
    have v1 := step 371851 271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 prime_371851 (by decide) (by decide) prime_271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 (by decide) (by decide) v0 (by decide)
    exact negChild (D := 7151) prime_371851 (by decide) (by decide) v1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 8778793553) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 5009) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 ∣ n := (show 298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 ∣ 2^(4*317)+1 by decide +kernel).trans ((lift rd).trans seed)
    exact negChild (D := 1658432609) prime_298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 (by decide) (by decide) v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 1085681) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 5114319759089) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 38938258001) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 150769 ∣ n := (show 150769 ∣ 2^(4*349)+1 by decide +kernel).trans ((lift rd).trans seed)
    exact negChild (D := 15077) prime_150769 (by decide) (by decide) v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem odd_prime_divisor_lower {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (eq : padicValNat 2 n = 4*m) (om : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (present : 5 ∣ n ∨ 11 ∣ n) :
    ∀ r : ℕ, r.Prime → r ∣ m → 251 ≤ r := by
  intro r rp rd
  exact (by decide : 251 ≤ 353).trans (odd_prime_divisor_lower_353 h rep eq om hc h7 present r rp rd)

/-- If the quotient of two successive factors is squarefree as part of the
whole seed, its prime factors have the full prime-power order. -/
private lemma component_spacing {r j q U : ℕ} (hr : r.Prime) (ro : Odd r)
    (qp : q.Prime) (qd : q ∣ U)
    (eq : 16^(r^(j+1))+1 = (16^(r^j)+1)*U)
    (sq : Squarefree (16^(r^(j+1))+1)) :
    r^(j+1) ∣ q-1 ∧ 8 ∣ q-1 ∧ orderOf (-(16 : ZMod q)) = r^(j+1) := by
  have rpos := hr.pos
  have qx : q ∣ 16^(r^(j+1))+1 := by rw [eq]; exact qd.mul_left _
  have no : ¬ q ∣ 16^(r^j)+1 := by
    intro h
    exact Nat.squarefree_iff_prime_squarefree.mp sq q qp (eq ▸ Nat.mul_dvd_mul h qd)
  have q2 : q ≠ 2 := by
    rintro rfl
    have ev : 2 ∣ 16^(r^(j+1)) := (by decide : 2 ∣ 16).trans (dvd_pow_self _ (by positivity))
    omega
  have : Fact q.Prime := ⟨qp⟩
  let g : ZMod q := -(16 : ZMod q)
  have pow_one (b : ℕ) (bo : Odd b) : g^b = 1 ↔ q ∣ 16^b+1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    dsimp [g]
    rw [bo.neg_pow]
    constructor <;> intro h <;> linear_combination -h
  have full := orderOf_dvd_of_pow_eq_one ((pow_one _ ro.pow).mpr qx)
  obtain ⟨i,hi,eqi⟩ := (Nat.dvd_prime_pow hr).mp full
  have oi : i = j+1 := by
    by_contra hn
    have dd : orderOf g ∣ r^j := eqi ▸ Nat.pow_dvd_pow r (by omega)
    obtain ⟨k,hk⟩ := dd
    apply no
    apply (pow_one _ ro.pow).mp
    rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
  have gz : g ≠ 0 := by
    intro h
    have z := (pow_one _ ro.pow).mpr qx
    rw [h, zero_pow (by positivity : r^(j+1) ≠ 0)] at z
    exact zero_ne_one z
  have hcard := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one gz)
  rw [eqi,oi] at hcard
  have ds : q ∣ (2^(r^(j+1)))^(2^2)+1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact qx
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt qp q2 ds
  exact ⟨hcard,⟨k,by omega⟩,eqi.trans (congrArg (r^·) oi)⟩

theorem sixteen_dvd_of_dvd_pow {M q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (qd : q ∣ 16^M+1) :
    16 ∣ q-1 := by
  have inst : Fact q.Prime := ⟨qp⟩
  have ds : q ∣ (2^M)^(2^2)+1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact qd
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt qp q2 ds
  have qpos := qp.two_le
  have q8 : q%8=1 := by omega
  obtain ⟨w,ew⟩ := (ZMod.exists_sq_eq_two_iff q2).mpr (Or.inl q8)
  have eq : (w^M)^(2^3) = (16 : ZMod q)^M := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    apply congrArg (·^M)
    calc
      w^(2^3) = (w*w)^4 := by ring
      _ = 16 := by rw [← ew]; norm_num
  have t : q ∣ (w.val^M)^(2^3)+1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_pow,ZMod.natCast_zmod_val,eq]
    simpa using (ZMod.natCast_eq_zero_iff _ q).mpr qd
  obtain ⟨z,hz⟩ := Nat.pow_pow_add_primeFactors_one_lt qp q2 t
  exact ⟨z,by omega⟩

/-- Counting possible distinct prime divisors by their spacing bounds their
product. This form takes an upper binary exponent for M as input. -/
private lemma spaced_product_48 {U M b : ℕ} (sq : Squarefree U) (pos : 0 < M)
    (cap : M ≤ 2^b) (large : 2^(3*M) < U)
    (sp : ∀ q ∈ U.primeFactors, 48*M ∣ q-1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ U ∧ 48*M ∣ q-1 ∧ 48*M^2 < (b+2)*q := by
  classical
  let S := U.primeFactors
  have rep (q : ℕ) (hq : q ∈ S) : ∃ k : ℕ, q = k*(48*M)+1 := by
    obtain ⟨k,hk⟩ := sp q hq
    have := (Nat.mem_primeFactors.mp hq).1.two_le
    exact ⟨k,by rw [Nat.mul_comm] at hk; omega⟩
  choose! K hK using rep
  by_contra! none
  have ub (q : ℕ) (hq : q ∈ S) : (b+2)*q ≤ 48*M^2 := by
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
    exact none q qp qd (sp q hq)
  have kpos (q : ℕ) (hq : q ∈ S) : 1 ≤ K q := by
    by_contra! small
    have eq := hK q hq
    rw [show K q = 0 by omega,zero_mul,zero_add] at eq
    have := (Nat.mem_primeFactors.mp hq).1.two_le
    omega
  have limit (q : ℕ) (hq : q ∈ S) : K q ≤ M/(b+2) := by
    have h : (K q*(b+2))*(48*M) ≤ M*(48*M) := calc
      _ = (b+2)*(K q*(48*M)) := by ring
      _ ≤ (b+2)*q := Nat.mul_le_mul_left _ (by have := hK q hq; omega)
      _ ≤ 48*M^2 := ub q hq
      _ = _ := by ring
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_of_mul_le_mul_right h (by positivity))
  have card : S.card ≤ M/(b+2) := by
    have bound := Finset.card_le_card_of_injOn (s := S) (t := Finset.Icc 1 (M/(b+2))) K
      (fun q hq => Finset.mem_Icc.mpr ⟨kpos q hq,limit q hq⟩)
      (fun p hp q hq e => (hK p hp).trans (e ▸ (hK q hq).symm))
    simpa using bound
  have point (q : ℕ) (hq : q ∈ S) : q ≤ 2^(2*b+6) := calc
    q ≤ (b+2)*q := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ 48*M^2 := ub q hq
    _ ≤ 2^6*(2^b)^2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left cap _)
    _ = 2^(2*b+6) := by rw [pow_add 2 (2*b) 6, Nat.mul_comm 2 b, pow_mul 2 b 2]; ring
  have product : U ≤ (2^(2*b+6))^S.card := calc
    U = ∏ q ∈ S, q := (Nat.prod_primeFactors_of_squarefree sq).symm
    _ ≤ ∏ _q ∈ S, 2^(2*b+6) := Finset.prod_le_prod' point
    _ = _ := by simp
  have ex : (2*b+6)*S.card ≤ 3*M := calc
    _ ≤ (3*(b+2))*(M/(b+2)) := Nat.mul_le_mul (by omega) card
    _ = 3*((b+2)*(M/(b+2))) := by ring
    _ ≤ 3*M := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  rw [← pow_mul] at product
  exact (Nat.not_lt_of_ge (product.trans (Nat.pow_le_pow_right (by decide : 0 < 2) ex))) large

/-- Each prime power M dividing the odd part of the 2-adic exponent
has its own cyclotomic factor, with all its primes equal to 1 modulo 48*M.
Squarefreeness makes their product large enough to force the displayed bound. -/
theorem large_prime_of_exponent_prime_power_48 {n m r j : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (eq : padicValNat 2 n = 4*m) (om : Odd m) (no17 : ¬17 ∣ padicValNat 2 n)
    (h7 : 7 ∣ n) (present : 5 ∣ n ∨ 11 ∣ n)
    (rp : r.Prime) (rb : 25 ≤ r) (div : r^(j+1) ∣ m) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ∣ 2^(padicValNat 2 n)+1 ∧
      48*r^(j+1) ∣ q-1 ∧ 48*(r^(j+1))^2 < ((r^(j+1)).log2+3)*q ∧ orderOf (-(16 : ZMod q)) = r^(j+1) := by
  let M := r^(j+1)
  let s := r^j
  have rpos := rp.pos
  have spos : 0 < s := by dsimp [s]; positivity
  have Mp : 0 < M := by dsimp [M]; positivity
  have mul : M = s*r := by simp [M,s,pow_succ]
  have rM : r ≤ M := mul ▸ Nat.le_mul_of_pos_left _ spos
  have mo := Nat.odd_iff.mp om
  have ha : padicValNat 2 n % 8 = 4 := by omega
  obtain ⟨seed,_,_,reject⟩ := arithmetic_context h rep ha h7 present
  have sq := seed_squarefree rep seed (by omega) no17
  have ro := rp.odd_of_ne_two (by omega)
  have D : 16^M+1 ∣ 2^(padicValNat 2 n)+1 := by
    obtain ⟨w,ew⟩ := div
    change m = M*w at ew
    have wo := (Nat.odd_mul.mp (ew ▸ om)).2
    rw [eq,ew, ← Nat.mul_assoc,pow_mul 2 (4*M) w,pow_mul 2 4 M]
    exact_mod_cast (by simpa using wo.nat_add_dvd_pow_add_pow (16^M) 1 : 16^M+1 ∣ (16^M)^w+1)
  have sqX := Squarefree.squarefree_of_dvd D sq
  obtain ⟨U,ue⟩ : 16^s+1 ∣ 16^M+1 := by
    rw [mul,pow_mul]
    simpa using ro.nat_add_dvd_pow_add_pow (16^s) 1
  have ux : U ∣ 16^M+1 := by rw [ue]; exact dvd_mul_left _ _
  have un := ux.trans (D.trans seed)
  have big : 2^(3*M) < U := by
    have r8 : 8*s ≤ M := by rw [mul,Nat.mul_comm s]; exact Nat.mul_le_mul_right s (by omega)
    have ep : 4*s+1 ≤ M := by omega
    have base : 16^s = 2^(4*s) := by rw [pow_mul]; rfl
    have lower : 16^s+1 ≤ 2^M := calc
      _ ≤ 2^(4*s+1) := by rw [base,pow_succ]; have := Nat.two_pow_pos (4*s); omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) ep
    by_contra! ub
    have bad := Nat.mul_le_mul lower ub
    rw [← ue, ← pow_add, show M+3*M = 4*M by omega, pow_mul] at bad
    change 16^M+1 ≤ 16^M at bad
    omega
  have cop : Nat.Coprime 48 M := by
    apply Nat.Coprime.pow_right
    have cp (t : ℕ) (ht : t ≤ 24) (pos : 0 < t) : t.Coprime r :=
      (rp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd pos hd; omega)).symm
    exact (cp 24 (by decide) (by decide)).mul_left (cp 2 (by decide) (by decide))
  have sp (q : ℕ) (hq : q ∈ U.primeFactors) : 48*M ∣ q-1 := by
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
    obtain ⟨qm,_,_⟩ := component_spacing rp ro qp qd ue sqX
    change M ∣ q-1 at qm
    have qpos : 0 < q-1 := by have := qp.two_le; omega
    have lim := Nat.le_of_dvd qpos qm
    have ng := reject q qp (by omega) (by omega) (by omega) (by omega) (qd.trans un)
    have n3 : ¬ 3 ∣ q := fun d => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp d; omega
    have div3 : 3 ∣ q-1 := by omega
    have q16 := sixteen_dvd_of_dvd_pow qp (by omega) (qd.trans ux)
    exact cop.mul_dvd_of_dvd_of_dvd ((by decide : Nat.Coprime 3 16).mul_dvd_of_dvd_of_dvd div3 q16) qm
  obtain ⟨q,qp,qd,spacing,limit⟩ := spaced_product_48 (Squarefree.squarefree_of_dvd ux sqX) Mp
    (Nat.le_of_lt (Nat.lt_log2_self (n := M))) big sp
  exact ⟨q,qp,qd.trans un,qd.trans (ux.trans D),spacing,by simpa only [Nat.add_assoc] using limit,(component_spacing rp ro qp qd ue sqX).2.2⟩


/-- The absolute bound obtained from the 48 M spacing and growth bound. -/
theorem witness_at_least_559153 {M q : ℕ} (mb : 353 ≤ M) (qp : q.Prime)
    (sp : 48*M ∣ q-1) (growth : 48*M^2 < (M.log2+3)*q) : 559153 ≤ q := by
  by_contra! small
  have pos := qp.two_le
  have ml := Nat.le_of_dvd (show 0 < q-1 by omega) sp
  have log : M.log2 ≤ 13 := by
    by_contra! lt
    have h := (Nat.le_log2 (by omega : M ≠ 0)).mp (show 14 ≤ M.log2 by omega)
    norm_num at h
    omega
  have lt : M < 512 := by
    by_contra! large
    have sq := Nat.pow_le_pow_left large 2
    have up := Nat.mul_le_mul (show M.log2+3 ≤ 16 by omega) (show q ≤ 559152 by omega)
    omega
  have log8 : M.log2 ≤ 8 := by
    by_contra! lt'
    have h := (Nat.le_log2 (by omega : M ≠ 0)).mp (show 9 ≤ M.log2 by omega)
    norm_num at h
    omega
  obtain ⟨k,hk⟩ := sp
  have large : 33 ≤ k := by
    by_contra! h
    have lim := Nat.mul_le_mul_left (48*M) (show k ≤ 32 by omega)
    have up := Nat.mul_le_mul_right q (show M.log2+3 ≤ 11 by omega)
    have bot := Nat.mul_le_mul_right M mb
    rw [← Nat.pow_two] at bot
    omega
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left 48 mb) large
  omega

theorem large_prime_of_exponent_prime_power {n m r j : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (eq : padicValNat 2 n = 4*m) (om : Odd m) (no17 : ¬17 ∣ padicValNat 2 n)
    (h7 : 7 ∣ n) (present : 5 ∣ n ∨ 11 ∣ n)
    (rp : r.Prime) (rb : 25 ≤ r) (div : r^(j+1) ∣ m) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ∣ 2^(padicValNat 2 n)+1 ∧
      24*r^(j+1) ∣ q-1 ∧ 24*(r^(j+1))^2 < ((r^(j+1)).log2+3)*q ∧ orderOf (-(16 : ZMod q)) = r^(j+1) := by
  obtain ⟨q,qp,qn,qs,sp,lg,ord⟩ := large_prime_of_exponent_prime_power_48 h rep eq om no17 h7 present rp rb div
  have scale : 24*r^(j+1) ∣ 48*r^(j+1) := ⟨2,by ring⟩
  exact ⟨q,qp,qn,qs,scale.trans sp,by omega,ord⟩

/-- The two divisor-sum terms coming from 2 and 17 are coprime whenever
17 is the sole repeated odd prime and the exponent of 2 is positive. -/
theorem coprime_two_and_seventeen {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ha : 0 < padicValNat 2 n) :
    (2^(padicValNat 2 n)+1).Coprime (17^(n.factorization 17)+1) := by
  classical
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra bad
  let g := (2^(padicValNat 2 n)+1).gcd (17^(n.factorization 17)+1)
  let q := g.minFac
  have qp : q.Prime := Nat.minFac_prime bad
  have left := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left _ _)
  have right := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right _ _)
  change q ∣ 2^(padicValNat 2 n)+1 at left
  change q ∣ 17^(n.factorization 17)+1 at right
  have hd := (rep 17).mpr rfl
  have e := ((by decide : Nat.Prime 17).pow_dvd_iff_le_factorization h.2.ne').mp hd.2.2
  have twod := dvd_pow_self 2 ha.ne'
  have q2 : q ≠ 2 := by rintro e; rw [e] at left; omega
  have q17 : q ≠ 17 := by
    intro v; rw [v] at right
    have := dvd_pow_self 17 (by omega : n.factorization 17 ≠ 0)
    omega
  have two := Nat.factorization_def n Nat.prime_two
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr (by omega),h.2.ne'⟩
  have m17 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 17),
    (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd.2.2,h.2.ne'⟩
  let f := fun p : ℕ => 1+p^n.factorization p
  have sub : ({2,17} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset m2 (Finset.singleton_subset_iff.mpr m17)
  have dvd := Finset.prod_dvd_prod_of_subset _ _ f sub
  rw [Finset.prod_pair (by decide : (2:ℕ) ≠ 17),
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at dvd
  have v : q*q ∣ 2*n := (Nat.mul_dvd_mul (show q ∣ f 2 by simpa [f,two,Nat.add_comm] using left)
    (show q ∣ f 17 by simpa [f,Nat.add_comm] using right)).trans dvd
  have cop := (qp.coprime_iff_not_dvd.mpr
    (fun d => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp d))).pow_left 2
  have dbl : q^2 ∣ n := cop.dvd_of_dvd_mul_left (by simpa only [pow_two] using v)
  exact q17 ((rep q).mp ⟨qp,q2,dbl⟩)

/-- The odd part m of the 2-adic exponent has no prime divisor below 251.
Each prime power M dividing m forces a prime in the 2 seed which does
not divide the 17 seed. This conclusion works with either 5 or 11 present. -/
theorem exponent_profile {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ha : padicValNat 2 n % 8 = 4) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (present : 5 ∣ n ∨ 11 ∣ n) :
    ∃ m : ℕ, padicValNat 2 n = 4*m ∧ 1 < m ∧
      (∀ r : ℕ, r.Prime → r ∣ m → 251 ≤ r) ∧
      (∀ r j : ℕ, r.Prime → r^(j+1) ∣ m →
      let M := r^(j+1)
      ∃ q : ℕ, q.Prime ∧ 100000 < q ∧ q ∣ n ∧ q ∣ 2^(padicValNat 2 n)+1 ∧
      ¬ q ∣ 17^(n.factorization 17)+1 ∧ 24*M ∣ q-1 ∧ 24*M^2 < (M.log2+3)*q ∧ orderOf (-(16 : ZMod q)) = M) := by
  let m := padicValNat 2 n / 4
  have eq : padicValNat 2 n = 4*m := by dsimp [m]; omega
  have om : Odd m := Nat.odd_iff.mpr (by omega)
  have five := (arithmetic_context h rep ha h7 present).2.1
  have lower := odd_prime_divisor_lower h rep eq om hc h7 present
  have no17 : ¬17 ∣ padicValNat 2 n := by
    intro d
    have v := Nat.dvd_gcd d (by decide : 17 ∣ 4849845)
    rw [hc.gcd_eq_one] at v; omega
  have cp := coprime_two_and_seventeen h rep (by omega)
  refine ⟨m,eq,by omega,lower,?_⟩
  intro r j rp div
  let M := r^(j+1)
  have rM : r ≤ M := by
    have p := rp.pos
    dsimp [M]; rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have rb := lower r rp ((dvd_pow_self r (by omega : j+1 ≠ 0)).trans div)
  obtain ⟨q,qp,qn,qx,spacing,limit,ord⟩ := large_prime_of_exponent_prime_power h rep eq om no17
    h7 present rp (by omega) div
  change 24*M ∣ q-1 at spacing
  change 24*M^2 < (M.log2+3)*q at limit
  have abs : 100000 < q := by
    by_contra! small
    have qpos : 0 < q-1 := by have := qp.two_le; omega
    have sp := Nat.le_of_dvd qpos spacing
    have log : M.log2 ≤ 12 := by
      by_contra! l
      have pp := (Nat.le_log2 (by omega : M ≠ 0)).mp (show 13 ≤ M.log2 by omega)
      norm_num at pp
      omega
    have s2 := Nat.pow_le_pow_left (show 251 ≤ M by omega) 2
    have up := Nat.mul_le_mul (show M.log2+3 ≤ 15 by omega) small
    omega
  exact ⟨q,qp,abs,qn,qx,qp.coprime_iff_not_dvd.mp (cp.coprime_dvd_left qx),spacing,limit,ord⟩

/-- Distinct prime powers in m require distinct large primes, since the
multiplicative order of -16 modulo a given prime has a single value. -/
theorem count_large_seed_primes {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (eq : padicValNat 2 n = 4*m) (ha : padicValNat 2 n % 8 = 4)
    (hc : (padicValNat 2 n).Coprime 4849845) (h7 : 7 ∣ n) (present : 5 ∣ n ∨ 11 ∣ n) :
    (m.divisors.filter IsPrimePow).card ≤
      ((2^(padicValNat 2 n)+1).primeFactors.filter (fun q => 100000 < q)).card := by
  classical
  obtain ⟨m',eq',_,_,all⟩ := exponent_profile h rep ha hc h7 present
  have e : m'=m := by omega
  subst m'
  let S := m.divisors.filter IsPrimePow
  let T := (2^(padicValNat 2 n)+1).primeFactors.filter (fun q => 100000 < q)
  have assign (M : ℕ) (hm : M ∈ S) : ∃ q : ℕ, q ∈ T ∧ orderOf (-(16 : ZMod q)) = M := by
    obtain ⟨md,pp⟩ := Finset.mem_filter.mp hm
    obtain ⟨r,k,rp,kp,ek⟩ := (isPrimePow_nat_iff M).mp pp
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
    obtain ⟨q,qp,big,_,qd,_,_,_,ord⟩ := all r j rp (ek ▸ (Nat.mem_divisors.mp md).1)
    exact ⟨q,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,qd,by positivity⟩,big⟩,ord.trans ek⟩
  choose! Q hQ using assign
  exact Finset.card_le_card_of_injOn (s := S) (t := T) Q (fun M hm => (hQ M hm).1)
    (fun x hx y hy f => (hQ x hx).2.symm.trans (f ▸ (hQ y hy).2))

/-- Minimum size of the exponent of 2 in the prime and composite cases. -/
theorem exponent_lower_bounds {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ea : padicValNat 2 n = 4*m) (mo : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (present : 5 ∣ n ∨ 11 ∣ n) :
    1412 ≤ padicValNat 2 n ∧ (¬ m.Prime → 498436 ≤ padicValNat 2 n) := by
  have om := Nat.odd_iff.mp mo
  have hmin := (arithmetic_context h rep (by omega) h7 present).2.1
  have lower := odd_prime_divisor_lower_353 h rep ea mo hc h7 present
  have rp := Nat.minFac_prime (by omega : m ≠ 1)
  have rd := Nat.minFac_dvd m
  have rb := lower m.minFac rp rd
  have mpos : 0 < m := by omega
  have mb := rb.trans (Nat.le_of_dvd mpos rd)
  refine ⟨by omega,?_⟩
  intro comp
  obtain ⟨t,eq⟩ := rd
  have ne : t ≠ 1 := by intro e; rw [e,mul_one] at eq; exact comp (eq ▸ rp)
  have td : t ∣ m := eq ▸ dvd_mul_left _ _
  have tp := Nat.minFac_prime ne
  have tf := Nat.minFac_dvd t
  have tb := (lower t.minFac tp (tf.trans td)).trans (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos td mpos) tf)
  have bound : 353*353 ≤ m := eq ▸ Nat.mul_le_mul rb tb
  omega

/-- Halving each successor of primes which are 1 modulo 8 transports
the product of these primes modulo 32 to a product modulo 16. -/
private lemma half_shift_product (S : Finset ℕ) (hs : ∀ q ∈ S, q % 8 = 1) :
    (∏ q ∈ S, q) % 8 = 1 ∧
    ((∏ q ∈ S, q)+1) ≡ 2*(∏ q ∈ S, (q+1)/2) [MOD 32] := by
  classical
  induction S using Finset.induction_on with
  | empty => norm_num [Nat.ModEq]
  | insert q T hq ih =>
    obtain ⟨h8,rel⟩ := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
    have q8 := hs q (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hq,Finset.prod_insert hq]
    let P := ∏ t ∈ T, t
    change P%8 = 1 at h8
    have prod8 : (q*P)%8 = 1 := by rw [Nat.mul_mod,q8,h8]
    refine ⟨prod8,?_⟩
    have qi : q = 8*(q/8)+1 := by omega
    have pi : P = 8*(P/8)+1 := by omega
    have dh : (q+1)/2 = 4*(q/8)+1 := by omega
    have ep : q*P+1 = (q+1)/2*(P+1)+32*((q/8)*(P/8)) := by
      rw [dh]; nlinarith only [congrArg₂ (·*·) qi pi,qi,pi,
        congrArg (fun k => (q/8)*k) pi]
    have e : q*P+1 ≡ (q+1)/2*(P+1) [MOD 32] := by
      change (q*P+1)%32 = _
      rw [ep]; simp
    exact (e.trans (rel.mul_left ((q+1)/2))).trans (by
      apply congrArg (fun z : ℕ => z%32); ring)

/-- An odd divisor of a number whose only repeated odd prime is 17 cannot
be 9 modulo 16 if its other factors all come from 5, 13 and 67. -/
private lemma outside_core {D n : ℕ} (dn : D ∣ n) (d9 : D%16=9)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17) :
    ∃ s : ℕ, s.Prime ∧ s ∣ D ∧ s ∉ ({2,5,13,17,67} : Finset ℕ) := by
  classical
  let K : Finset ℕ := {5,13,17,67}
  have dz : D ≠ 0 := by omega
  by_contra! no
  have sub : D.primeFactors ⊆ K := by
    intro p hp
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
    have h := no p pp pd
    have ne : p ≠ 2 := by rintro rfl; omega
    simpa [K,ne] using h
  have prod : D = ∏ p ∈ K, p^D.factorization p := calc
    D = ∏ p ∈ D.primeFactors, p^D.factorization p := Nat.prod_primeFactors_pow_factorization dz
    _ = _ := Finset.prod_subset sub (fun p _ hn => by
      rw [← Nat.support_factorization] at hn
      rw [Finsupp.notMem_support_iff.mp hn,pow_zero])
  have exponent (p : ℕ) (pp : p.Prime) (p2 : p ≠ 2) (p17 : p ≠ 17) :
      D.factorization p ≤ 1 := by
    by_contra! large
    exact p17 ((rep p).mp ⟨pp,p2,((pp.pow_dvd_iff_le_factorization dz).mpr large).trans dn⟩)
  have v5 := exponent 5 (by decide) (by decide) (by decide)
  have v13 := exponent 13 (by decide) (by decide) (by decide)
  have v67 := exponent 67 (by decide) (by decide) (by decide)
  have strip17 := (show 17 ≡ 1 [MOD 16] by decide).pow (D.factorization 17)
  have rem : (17^(D.factorization 17))%16 = 1 := by simpa [Nat.ModEq] using strip17
  simp only [K, Finset.prod_insert (by decide : 5 ∉ ({13,17,67} : Finset ℕ)),
    Finset.prod_insert (by decide : 13 ∉ ({17,67} : Finset ℕ)),
    Finset.prod_insert (by decide : 17 ∉ ({67} : Finset ℕ)),Finset.prod_singleton] at prod
  have v := congrArg (fun k => k%16) prod
  change D%16 = _ at v
  rw [d9] at v
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp v5 with e5 | e5 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp v13 with e13 | e13 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp v67 with e67 | e67 <;>
    simp only [e5,e13,e67,pow_zero,pow_one] at v <;>
    simp [Nat.mul_mod,rem] at v

private lemma successor_sources {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    {s q : ℕ} (sp : s.Prime) (s2 : s ≠ 2) (s17 : s ≠ 17)
    (qp : q.Prime) (q2 : q ≠ 2) (q17 : q ≠ 17) (qn : q ∣ n) (edge : s ∣ q+1) :
    s ∣ n ∧ ¬ s ∣ 2^(padicValNat 2 n)+1 ∧ ¬ s ∣ 17^(n.factorization 17)+1 ∧
    ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 17 → t ∣ n → s ∣ t+1 → q=t := by
  classical
  have pr : Nat.Prime 17 := by decide
  obtain ⟨zn,simple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' rep
  obtain ⟨hP,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨pr,zn,h.2.ne'⟩) (by decide) simple
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({17} : Finset ℕ))
  have hm (p : ℕ) (hp : p.Prime) (np2 : p ≠ 2) (np17 : p ≠ 17) (pn : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨np2,Nat.mem_primeFactors.mpr ⟨hp,pn,h.2.ne'⟩⟩,
      by simpa using np17⟩
  have qmem := hm q qp q2 q17 qn
  have sx : s ∉ ({17} : Finset ℕ) := by simpa using s17
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17^n.factorization 17 → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc pr).mp (hc.dvd_of_dvd_pow hd))
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨close,_,unique,banTwo,_,_,_,ban17⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK E
  have sm : s ∈ P := close s sp s2 sx q qmem edge
  exact ⟨Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp sm).1).2,
    fun d => banTwo s sp s2 sx d q qmem edge,
    fun d => ban17 s sp s2 sx (by rwa [Nat.add_comm]) q qmem edge,
    fun t tp t2 t17 tn st => unique s sp s2 sx q qmem t (hm t tp t2 t17 tn) edge st⟩

private lemma prime_component {n m r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ea : padicValNat 2 n = 4*m) (mo : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (h5 : 5 ∣ n) (rp : r.Prime) (rd : r ∣ m) :
    ∃ U : ℕ, 16^r+1 = 17*U ∧ Squarefree U ∧
      ∀ q ∈ U.primeFactors, q.Prime ∧ q ∣ n ∧ q ∣ 2^(padicValNat 2 n)+1 ∧
        67 < q ∧ q%8=1 ∧ orderOf (-(16 : ZMod q)) = r := by
  have rb := odd_prime_divisor_lower h rep ea mo hc h7 (Or.inl h5) r rp rd
  have ro := rp.odd_of_ne_two (by omega)
  have mm := Nat.odd_iff.mp mo
  have ha : padicValNat 2 n % 8 = 4 := by omega
  obtain ⟨seed,_,_,_⟩ := arithmetic_context h rep ha h7 (Or.inl h5)
  have no17 : ¬ 17 ∣ padicValNat 2 n := by
    intro d
    have g := Nat.dvd_gcd d (by decide : 17 ∣ 4849845)
    rw [hc.gcd_eq_one] at g; omega
  have square := seed_squarefree rep seed (by omega) no17
  have dv : 16^r+1 ∣ 2^(padicValNat 2 n)+1 := by
    obtain ⟨w,ew⟩ := rd
    have wo := (Nat.odd_mul.mp (ew ▸ mo)).2
    rw [ea,ew, ← Nat.mul_assoc,pow_mul 2 (4*r) w,pow_mul 2 4 r]
    simpa using wo.nat_add_dvd_pow_add_pow (16^r) 1
  obtain ⟨U,ue⟩ : 17 ∣ 16^r+1 := by simpa using ro.nat_add_dvd_pow_add_pow 16 1
  have ux : U ∣ 16^r+1 := by rw [ue]; exact dvd_mul_left _ _
  have un := ux.trans (dv.trans seed)
  have sqX := Squarefree.squarefree_of_dvd dv square
  have info (q : ℕ) (hq : q ∈ U.primeFactors) : q.Prime ∧ q ∣ n ∧ q ∣ 2^(padicValNat 2 n)+1 ∧
      67 < q ∧ q%8=1 ∧ orderOf (-(16 : ZMod q)) = r := by
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
    obtain ⟨ord,q8,exactOrd⟩ := component_spacing (j:=0) rp ro qp qd (by simpa using ue) (by simpa using sqX)
    simp only [Nat.zero_add,pow_one] at ord exactOrd
    have l := Nat.le_of_dvd (show 0 < q-1 by have := qp.two_le; omega) ord
    exact ⟨qp,qd.trans un,qd.trans (ux.trans dv),by omega,by omega,exactOrd⟩
  exact ⟨U,ue,Squarefree.squarefree_of_dvd ux sqX,info⟩

/-- For each prime r in the odd part of the exponent, the factors of
(16^r+1)/17 force another simple prime through q+1. This prime lies
outside both original divisor-sum terms and the small fixed primes. -/
theorem new_prime_from_successor {n m r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ea : padicValNat 2 n = 4*m) (mo : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (h5 : 5 ∣ n) (h13 : 13 ∣ n) (rp : r.Prime) (rd : r ∣ m) :
    ∃ q s : ℕ, q.Prime ∧ 67 < q ∧ q ∣ n ∧ q ∣ 2^(padicValNat 2 n)+1 ∧
      orderOf (-(16 : ZMod q)) = r ∧ s.Prime ∧ s ∣ n ∧ s ∣ q+1 ∧
      s ∉ ({2,3,5,7,13,17,67} : Finset ℕ) ∧
      ¬ s ∣ 2^(padicValNat 2 n)+1 ∧ ¬ s ∣ 17^(n.factorization 17)+1 := by
  classical
  obtain ⟨U,ue,sqU,info⟩ := prime_component h rep ea mo hc h7 h5 rp rd
  let S := U.primeFactors
  let D := ∏ q ∈ S, (q+1)/2
  have d9 : D%16=9 := by
    have p := (half_shift_product S (fun q hq => (info q hq).2.2.2.2.1)).2
    have sprod : (∏ q ∈ S, q) = U :=
      Nat.prod_primeFactors_of_squarefree sqU
    rw [sprod] at p
    change (U+1)%32 = (2*D)%32 at p
    have lo := (show 32 ∣ 16^2 by decide).trans (Nat.pow_dvd_pow 16 rp.two_le)
    omega
  let f := fun q : ℕ => 1+q^n.factorization q
  have sub : S ⊆ n.primeFactors := fun q hq =>
    Nat.mem_primeFactors.mpr ⟨(info q hq).1,(info q hq).2.1,h.2.ne'⟩
  obtain ⟨_,simple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' rep
  have dsum : D ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
    apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ f sub)
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    obtain ⟨qp,_,_,bound,rem,_⟩ := info q hq
    dsimp [f]
    rw [simple q (sub hq) (by omega) (by omega),pow_one,Nat.add_comm]
    exact Nat.div_dvd_of_dvd (by omega)
  have dOdd : Odd D := Nat.odd_iff.mpr (by omega)
  obtain ⟨s,sp,sd,out⟩ := outside_core (dOdd.coprime_two_right.dvd_of_dvd_mul_left dsum) d9 rep
  change s ∣ ∏ q ∈ S, (q+1)/2 at sd
  obtain ⟨q,hq,edge⟩ := (Prime.dvd_finsetProd_iff sp.prime _).mp sd
  obtain ⟨qp,qn,qx,bound,rem,ord⟩ := info q hq
  have e : s ∣ q+1 := edge.trans (Nat.div_dvd_of_dvd (by omega))
  have s2 : s ≠ 2 := fun v => out (v ▸ (by decide : 2 ∈ ({2,5,13,17,67} : Finset ℕ)))
  have s17 : s ≠ 17 := fun v => out (v ▸ (by decide : 17 ∈ ({2,5,13,17,67} : Finset ℕ)))
  obtain ⟨sn,not2,not17,only⟩ := successor_sources h rep sp s2 s17 qp (by omega) (by omega) qn e
  have no3 : s ≠ 3 := by
    intro se
    have := only 5 (by decide) (by decide) (by decide) h5 (se ▸ (by decide : 3 ∣ 5+1))
    omega
  have no7 : s ≠ 7 := by
    intro se
    have := only 13 (by decide) (by decide) (by decide) h13 (se ▸ (by decide : 7 ∣ 13+1))
    omega
  have out' : s ∉ ({2,3,5,7,13,17,67} : Finset ℕ) := by
    simpa [no3,no7] using out
  exact ⟨q,s,qp,bound,qn,qx,ord,sp,sn,e,out',not2,not17⟩

/-- Distinct prime divisors of the exponent force distinct additional primes
of n, outside the prime factors of both divisor-sum terms. -/
theorem count_new_successor_primes {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ea : padicValNat 2 n = 4*m) (mo : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (h5 : 5 ∣ n) (h13 : 13 ∣ n) :
    m.primeFactors.card ≤ (n.primeFactors.filter (fun s =>
      s ∉ ({2,3,5,7,13,17,67} : Finset ℕ) ∧
      ¬ s ∣ 2^(padicValNat 2 n)+1 ∧ ¬ s ∣ 17^(n.factorization 17)+1)).card := by
  classical
  let T := n.primeFactors.filter (fun s => s ∉ ({2,3,5,7,13,17,67} : Finset ℕ) ∧
    ¬ s ∣ 2^(padicValNat 2 n)+1 ∧ ¬ s ∣ 17^(n.factorization 17)+1)
  have assign (r : ℕ) (hr : r ∈ m.primeFactors) : ∃ q s : ℕ, s ∈ T ∧
      q.Prime ∧ 67 < q ∧ q ∣ n ∧ orderOf (-(16 : ZMod q)) = r ∧ s ∣ q+1 := by
    obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hr
    obtain ⟨q,s,qp,big,qn,_,ord,sp,sn,edge,out,na,ne⟩ :=
      new_prime_from_successor h rep ea mo hc h7 h5 h13 rp rd
    exact ⟨q,s,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨sp,sn,h.2.ne'⟩,out,na,ne⟩,
      qp,big,qn,ord,edge⟩
  choose! Q W hw using assign
  apply Finset.card_le_card_of_injOn (s := m.primeFactors) (t := T) W (fun r hr => (hw r hr).1)
  intro x hx y hy same
  obtain ⟨sx,qpx,bx,nx,ox,ex⟩ := hw x hx
  obtain ⟨_,qpy,by',ny,oy,ey⟩ := hw y hy
  obtain ⟨memb,out,_,_⟩ := Finset.mem_filter.mp sx
  have sp := Nat.prime_of_mem_primeFactors memb
  have s2 : W x ≠ 2 := fun e => out (e ▸ (by decide : 2 ∈ ({2,3,5,7,13,17,67} : Finset ℕ)))
  have s17 : W x ≠ 17 := fun e => out (e ▸ (by decide : 17 ∈ ({2,3,5,7,13,17,67} : Finset ℕ)))
  have only := (successor_sources h rep sp s2 s17 qpx (by omega) (by omega) nx ex).2.2.2
  have eq := only (Q y) qpy (by omega) (by omega) ny (same ▸ ey)
  exact ox.symm.trans (eq ▸ oy)

private lemma collision_residue {p d b r : ℕ} (period : 16^d ≡ 1 [MOD p])
    (hit : p ∣ 16^b+18) (res : r%d = b) : p ∣ 16^r+18 := by
  have power : 16^r ≡ 16^b [MOD p] := calc
    16^r = 16^(d*(r/d)+r%d) := congrArg (fun z => 16^z) (Nat.div_add_mod r d).symm
    _ ≡ 16^b [MOD p] := by
      rw [pow_add,pow_mul,res]
      simpa using (period.pow (r/d)).mul_right (16^b)
  exact (Nat.modEq_zero_iff_dvd.mp ((power.add_right 18).trans (Nat.modEq_zero_iff_dvd.mpr hit)))

/-- A prime divisor of 16^r+18 that would duplicate the contribution of 5
to 3 forces the r-component of 16^m+1 to have at least two distinct primes. -/
theorem two_component_primes_of_collision {n m r p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ t, t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n ↔ t = 17)
    (ea : padicValNat 2 n = 4*m) (mo : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (h5 : 5 ∣ n) (rp : r.Prime) (rd : r ∣ m)
    (pp : p.Prime) (big : 5 < p) (p17 : p ≠ 17) (rem : p%3 = 2) (hit : p ∣ 16^r+18) :
    2 ≤ ((16^r+1)/17).primeFactors.card := by
  classical
  obtain ⟨U,ue,sqU,info⟩ := prime_component h rep ea mo hc h7 h5 rp rd
  have pos := Nat.pow_le_pow_right (by decide : 0 < 16) rp.two_le
  norm_num at pos
  have nz : U ≠ 0 := by omega
  have ne : U ≠ 1 := by omega
  have composite : ¬ U.Prime := by
    intro up
    obtain ⟨_,un,_,bound,_,_⟩ := info U (Nat.mem_primeFactors.mpr ⟨up,dvd_rfl,nz⟩)
    have pd : p ∣ 17*(U+1) := by
      convert hit using 1; omega
    have edge := (pp.dvd_mul.mp pd).resolve_left (fun d =>
      p17 ((Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 17)).mp d))
    have pn := (successor_sources h rep pp (by omega) p17 up (by omega) (by omega) un edge).1
    have only := (successor_sources h rep (by decide : Nat.Prime 3) (by decide) (by decide)
      (by decide : Nat.Prime 5) (by decide) (by decide) h5 (by decide : 3 ∣ 5+1)).2.2.2
    have eq := only p pp (by omega) p17 pn (by omega)
    omega
  let q := U.minFac
  have qp := Nat.minFac_prime ne
  obtain ⟨v,hv⟩ := Nat.minFac_dvd U
  change U=q*v at hv
  have one : v ≠ 1 := by intro e; rw [e,mul_one] at hv; exact composite (hv ▸ qp)
  have vp := Nat.minFac_prime one
  have vd := Nat.minFac_dvd v
  have vu : v ∣ U := hv ▸ dvd_mul_left _ _
  have distinct : q ≠ v.minFac := by
    intro eq
    apply Nat.squarefree_iff_prime_squarefree.mp sqU q qp
    rw [hv]
    exact Nat.mul_dvd_mul_left q (eq ▸ vd)
  rw [ue,Nat.mul_div_cancel_left _ (by decide : 0 < 17)]
  exact Finset.one_lt_card.mpr ⟨q,Nat.mem_primeFactors.mpr ⟨qp,Nat.minFac_dvd U,nz⟩,
    v.minFac,Nat.mem_primeFactors.mpr ⟨vp,vd.trans vu,nz⟩,distinct⟩

set_option maxRecDepth 3000 in
/-- Eight residue classes where the prime-exponent component must split. -/
theorem two_component_primes_of_residue {n m r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ea : padicValNat 2 n = 4*m) (mo : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (h5 : 5 ∣ n) (rp : r.Prime) (rd : r ∣ m)
    (res : r%5=3 ∨ r%29=18 ∨ r%41=26 ∨ r%53=22 ∨ r%17=2 ∨
      r%89=32 ∨ r%113=108 ∨ r%95=64) : 2 ≤ ((16^r+1)/17).primeFactors.card := by
  have usePeriod (p d b : ℕ) (hp : p.Prime) (big : 5 < p) (ne : p ≠ 17) (rem : p%3=2)
      (period : 16^d ≡ 1 [MOD p]) (hit : p ∣ 16^b+18) (rr : r%d=b) :=
    two_component_primes_of_collision h rep ea mo hc h7 h5 rp rd hp big ne rem
      (collision_residue period hit rr)
  rcases res with e | e | e | e | e | e | e | e
  · exact usePeriod 11 5 3 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) e
  · exact usePeriod 59 29 18 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) e
  · exact usePeriod 83 41 26 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) e
  · exact usePeriod 107 53 22 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) e
  · exact usePeriod 137 17 2 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) e
  · exact usePeriod 179 89 32 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) e
  · exact usePeriod 227 113 108 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) e
  · exact usePeriod 761 95 64 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) e

/-- Every prime power in the odd exponent has a prime of size at least
559153 in the divisor-sum term coming from 2. -/
theorem large_component_witness {n m r j : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (eq : padicValNat 2 n = 4*m) (om : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (present : 5 ∣ n ∨ 11 ∣ n) (rp : r.Prime) (div : r^(j+1) ∣ m) :
    ∃ q : ℕ, q.Prime ∧ 559153 ≤ q ∧ q ∣ n ∧ q ∣ 2^(padicValNat 2 n)+1 ∧
      48*r^(j+1) ∣ q-1 ∧ orderOf (-(16 : ZMod q))=r^(j+1) := by
  have rb := odd_prime_divisor_lower_353 h rep eq om hc h7 present r rp
    ((dvd_pow_self _ (by omega : j+1 ≠ 0)).trans div)
  have no17 : ¬17 ∣ padicValNat 2 n := by
    intro dv
    have v := Nat.dvd_gcd dv (by decide : 17 ∣ 4849845)
    rw [hc.gcd_eq_one] at v
    omega
  obtain ⟨q,qp,qn,qx,sp,lg,ord⟩ := large_prime_of_exponent_prime_power_48 h rep eq om no17 h7 present rp (by omega) div
  have rm : r ≤ r^(j+1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (pow_pos rp.pos _)
  exact ⟨q,qp,witness_at_least_559153 (rb.trans rm) qp sp lg,qn,qx,sp,ord⟩

/-- The prime-exponent component remembers its exponent modulo 17. -/
private lemma component_mod_seventeen {r U : ℕ} (odd : Odd r) (eq : 16^r+1=17*U) :
    U ≡ r [MOD 17] := by
  obtain ⟨k,hk⟩ := odd
  have lift (t : ℕ) : (16^(2*t+1)+1)%289 = (17*(2*t+1))%289 := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [show 2*(t+1)+1=2*t+1+2 by omega, pow_add]
      change (16^(2*t+1)*256+1)%289 = _ 
      omega
  apply Nat.ModEq.mul_left_cancel' (by decide : 17 ≠ 0)
  rw [← eq,hk]
  exact lift k

private lemma component_uniform_negative {U T : ℕ} (sq : Squarefree U)
    (allneg : ∀ q ∈ U.primeFactors, T ∣ q+1) :
    U ≡ 1 [MOD T] ∨ T ∣ U+1 := by
  have eq : (U : ZMod T) = (-1 : ZMod T)^U.primeFactors.card := calc
    (U : ZMod T) = ∏ q ∈ U.primeFactors, (q : ZMod T) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree sq]
    _ = ∏ _q ∈ U.primeFactors, (-1 : ZMod T) := by
      apply Finset.prod_congr rfl
      intro q hq
      have d := (ZMod.natCast_eq_zero_iff _ _).mpr (allneg q hq)
      push_cast at d
      linear_combination d
    _ = _ := Finset.prod_const _
  rcases neg_one_pow_eq_or (ZMod T) U.primeFactors.card with pos | neg
  · left
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_one] using eq.trans pos)
  · right
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [eq,neg,neg_add_cancel]

/-- Except for the two residues ±1 modulo 17, a prime divisor of the
component has an odd successor part completely free of the repeated prime.
All primes in that squarefree successor part lie outside both original terms. -/
theorem squarefree_successor_of_component {n m r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ea : padicValNat 2 n = 4*m) (mo : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (h5 : 5 ∣ n) (rp : r.Prime) (rd : r ∣ m)
    (plus : r%17 ≠ 1) (minus : r%17 ≠ 16) :
    ∃ q d : ℕ, q.Prime ∧ q ∣ (16^r+1)/17 ∧ q ∣ n ∧ q+1=2*d ∧
      12*r+1 ≤ d ∧ d ∣ n ∧ Squarefree d ∧ ¬ 17 ∣ d ∧
      ∀ s ∈ d.primeFactors, ¬ s ∣ 2^(padicValNat 2 n)+1 ∧ ¬ s ∣ 17^(n.factorization 17)+1 := by
  classical
  obtain ⟨U,ue,sq,info⟩ := prime_component h rep ea mo hc h7 h5 rp rd
  have odd := (Nat.odd_mul.mp ((show ∃ t, m=r*t from rd).choose_spec ▸ mo)).1
  have mod17 := component_mod_seventeen odd ue
  have find : ∃ q ∈ U.primeFactors, ¬ 17 ∣ q+1 := by
    by_contra! allneg
    have a := component_uniform_negative sq allneg
    change U%17=1 ∨ 17 ∣ U+1 at a
    change U%17=r%17 at mod17
    omega
  obtain ⟨q,hq,no17⟩ := find
  obtain ⟨qp,qn,_,bound,q8,ord⟩ := info q hq
  let d := (q+1)/2
  have twice : q+1 = 2*d := by dsimp [d]; omega
  have dOdd : Odd d := Nat.odd_iff.mpr (by dsimp [d]; omega)
  have d17 : ¬17 ∣ d := fun e => no17 (twice ▸ e.mul_left 2)
  have hyp := Nat.odd_iff.mp mo
  obtain ⟨_,_,_,reject⟩ := arithmetic_context h rep (by omega) h7 (Or.inl h5)
  have q3 := reject q qp (by omega) (by omega) (by omega) (by omega) qn
  have qn3 : ¬ 3 ∣ q := fun e => (show 3 ≠ q by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp e)
  have : Fact q.Prime := ⟨qp⟩
  have gn : -(16 : ZMod q) ≠ 0 := by
    rw [neg_ne_zero]
    intro zero
    have div := (ZMod.natCast_eq_zero_iff 16 q).mp (by simpa only [Nat.cast_ofNat] using zero)
    have := Nat.le_of_dvd (by decide : 0<16) div
    omega
  have dr := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one gn)
  rw [ord] at dr
  have rb := odd_prime_divisor_lower h rep ea mo hc h7 (Or.inl h5) r rp rd
  have cop : Nat.Coprime 24 r := (rp.coprime_iff_not_dvd.mpr (fun e =>
    (by have := Nat.le_of_dvd (by decide : 0 < 24) e; omega))).symm
  have sp : 24*r ∣ q-1 := cop.mul_dvd_of_dvd_of_dvd (by omega) dr
  have low := Nat.le_of_dvd (show 0 < q-1 by omega) sp
  have mem := Nat.mem_primeFactors.mpr ⟨qp,qn,h.2.ne'⟩
  obtain ⟨_,simple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' rep
  have qterm := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) mem
  rw [simple q mem (by omega) (by omega),pow_one, Nat.add_comm 1 q,
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at qterm
  have dqn : d ∣ q+1 := twice ▸ dvd_mul_left d 2
  have dn := dOdd.coprime_two_right.dvd_of_dvd_mul_left (dqn.trans qterm)
  have ds : Squarefree d := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro p pp pd
    rw [← pow_two] at pd
    have p2 : p ≠ 2 := by rintro rfl; have := (dvd_pow_self 2 (by decide : 2 ≠ 0)).trans pd; have := Nat.odd_iff.mp dOdd; omega
    have pp17 := (rep p).mp ⟨pp,p2,pd.trans dn⟩
    exact d17 (pp17 ▸ (dvd_pow_self p (by decide : 2 ≠ 0)).trans pd))
  have outside (s : ℕ) (hs : s ∈ d.primeFactors) := by
    obtain ⟨ps,sd,_⟩ := Nat.mem_primeFactors.mp hs
    have s2 : s ≠ 2 := by rintro rfl; have := Nat.odd_iff.mp dOdd; omega
    have s17 : s ≠ 17 := fun e => d17 (e ▸ sd)
    have src := successor_sources h rep ps s2 s17 qp (by omega) (by omega) qn (sd.trans dqn)
    exact And.intro src.2.1 src.2.2.1
  refine ⟨q,d,qp,?_,qn,twice,by omega,dn,ds,d17,outside⟩
  rw [ue,Nat.mul_div_cancel_left _ (by decide : 0<17)]
  exact Nat.dvd_of_mem_primeFactors hq

/-- A uniform cap on the primes outside both divisor-sum terms bounds r
in every nonexceptional residue class modulo 17. -/
theorem exponent_bound_of_successor_cap {n m r B : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ea : padicValNat 2 n = 4*m) (mo : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (h5 : 5 ∣ n) (rp : r.Prime) (rd : r ∣ m)
    (plus : r%17 ≠ 1) (minus : r%17 ≠ 16)
    (cap : ∀ s ∈ n.primeFactors, ¬ s ∣ 2^(padicValNat 2 n)+1 →
      ¬ s ∣ 17^(n.factorization 17)+1 → s ≤ B) : 12*r+1 ≤ B.factorial := by
  obtain ⟨_,d,_,_,_,_,bound,dn,ds,_,out⟩ := squarefree_successor_of_component h rep ea mo hc h7 h5 rp rd plus minus
  apply bound.trans
  apply Nat.le_of_dvd (Nat.factorial_pos B)
  have sub : d.primeFactors ⊆ Finset.Ico 1 (B+1) := by
    intro s sm
    obtain ⟨ps,sd,_⟩ := Nat.mem_primeFactors.mp sm
    have sn := Nat.mem_primeFactors.mpr ⟨ps,sd.trans dn,h.2.ne'⟩
    have no := out s sm
    exact Finset.mem_Ico.mpr ⟨ps.pos,Nat.lt_succ_of_le (cap s sn no.1 no.2)⟩
  have prod := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) sub
  simpa only [Nat.prod_primeFactors_of_squarefree ds,Finset.prod_Ico_id_eq_factorial] using prod

theorem component_distance {r s U V : ℕ} (ro : Odd r) (so : Odd s) (lt : s < r)
    (u : 16^r+1=17*U) (v : 16^s+1=17*V) :
    padicValNat 17 (U-V) = padicValNat 17 (r-s) := by
  have hp : Fact (Nat.Prime 17) := ⟨by decide⟩
  have op := Nat.odd_iff.mp ro
  have os := Nat.odd_iff.mp so
  let k := (r-s)/2
  have ek : r=s+2*k := by dsimp [k]; omega
  have kn : k ≠ 0 := by omega
  have large := Nat.pow_le_pow_right (by decide : 0 < 256) (show 1 ≤ k by omega)
  simp only [pow_one] at large
  have poweq : 16^r=16^s * 256^k := by rw [ek,pow_add,pow_mul]; rfl
  have UV : V < U := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 16) lt
    omega
  have eu : 17*(U-V)=16^s*(256^k-1) := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib,Nat.mul_one,← poweq]
    omega
  have ev := congrArg (padicValNat 17) eu
  rw [padicValNat.mul (by decide : 17 ≠ 0) (by omega),
      padicValNat.mul (by positivity : 16^s ≠ 0) (by omega)] at ev
  have lte := padicValNat.pow_sub_pow (p:=17) (x:=256) (y:=1)
    (by decide : Odd 17) (by decide) (by decide) (by decide) kn
  rw [one_pow] at lte
  have v16 := padicValNat.eq_zero_of_not_dvd
    (show ¬ 17 ∣ 16^s by intro hd; exact (by decide : ¬ 17 ∣ 16) (hp.out.dvd_of_dvd_pow hd))
  have v2 := padicValNat.eq_zero_of_not_dvd (by decide : ¬ 17 ∣ 2)
  have v17 := padicValNat.self (by decide : 1 < 17)
  have v255 : padicValNat 17 (256-1)=1 := by decide +kernel
  rw [show r-s = 2*k by omega,padicValNat.mul (by decide : 2 ≠ 0) kn]
  omega

theorem component_isometry {r s U V : ℕ} (ro : Odd r) (so : Odd s)
    (u : 16^r+1=17*U) (v : 16^s+1=17*V) (k : ℕ) :
    U ≡ V [MOD 17^k] ↔ r ≡ s [MOD 17^k] := by
  have aux {r s U V : ℕ} (ro : Odd r) (so : Odd s) (lt : r < s)
      (u : 16^r+1=17*U) (v : 16^s+1=17*V) :
      U ≡ V [MOD 17^k] ↔ r ≡ s [MOD 17^k] := by
    have w := Nat.pow_lt_pow_right (by decide : 1 < 16) lt
    have uv : U < V := by omega
    rw [Nat.modEq_iff_dvd' uv.le,Nat.modEq_iff_dvd' lt.le,
      Nat.pow_dvd_iff_le_padicValNat (by decide : 17 ≠ 1) (Nat.sub_ne_zero_of_lt uv),
      Nat.pow_dvd_iff_le_padicValNat (by decide : 17 ≠ 1) (Nat.sub_ne_zero_of_lt lt),
      component_distance so ro lt v u]
  rcases lt_trichotomy r s with h | e | h
  · exact aux ro so h u v
  · subst s; have : U=V := by omega
    subst V; exact ⟨fun _ => Nat.ModEq.refl r,fun _ => Nat.ModEq.refl U⟩
  · exact ⟨fun a => ((aux so ro h v u).mp a.symm).symm,fun b => ((aux so ro h v u).mpr b.symm).symm⟩

private lemma component_sub_one_val {r U : ℕ} (ro : Odd r) (rb : 1 < r) (u : 16^r+1=17*U) :
    padicValNat 17 (U-1)=padicValNat 17 (r-1) :=
  component_distance ro (by decide : Odd 1) rb u (by decide : 16^1+1=17*1)

/-- All odd exponents whose component is -1 modulo a given power of 17
occupy exactly one residue class. -/
theorem negative_component_class (k : ℕ) : ∃ b : ℕ, Odd b ∧
    ∀ {r U : ℕ}, Odd r → 16^r+1=17*U →
      (17^k ∣ U+1 ↔ r ≡ b [MOD 17^k]) := by
  classical
  let N := 17^k
  have np : 0 < N := by dsimp [N]; positivity
  have no : N%2=1 := Nat.odd_iff.mp ((by decide : Odd 17).pow (n := k))
  let R (i : Fin N) := if (i:ℕ)%2=1 then (i:ℕ) else (i:ℕ)+N
  have oddR (i : Fin N) : Odd (R i) := by
    rw [Nat.odd_iff]
    dsimp [R]
    split <;> omega
  have eqR (i : Fin N) : R i ≡ (i:ℕ) [MOD N] := by
    dsimp [R]
    split
    · rfl
    · simp [Nat.ModEq]
  let U (i : Fin N) := (16^(R i)+1)/17
  have eqU (i : Fin N) : 16^(R i)+1=17*U i := by
    have d : 17 ∣ 16^(R i)+1 := by simpa using (oddR i).nat_add_dvd_pow_add_pow 16 1
    exact (Nat.mul_div_cancel' d).symm
  let F (i : Fin N) : Fin N := ⟨U i % N,Nat.mod_lt _ np⟩
  have inj : Function.Injective F := by
    intro i j eq
    have h : U i ≡ U j [MOD N] := congrArg Fin.val eq
    have t := (component_isometry (oddR i) (oddR j) (eqU i) (eqU j) k).mp h
    have z := ((eqR i).symm.trans t).trans (eqR j)
    exact Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using z)
  obtain ⟨i,fi⟩ := Finite.surjective_of_injective inj ⟨N-1,by omega⟩
  refine ⟨R i,oddR i,?_⟩
  have di : N ∣ U i+1 := by
    have rt : U i ≡ N-1 [MOD N] := by
      dsimp [Nat.ModEq]
      rw [Nat.mod_eq_of_lt (show N-1 < N by omega)]
      exact congrArg Fin.val fi
    have e := rt.add_right 1
    rw [show N-1+1=N by omega] at e
    exact Nat.modEq_zero_iff_dvd.mp (e.trans (dvd_refl N).modEq_zero_nat)
  intro r W ro wu
  have iso := component_isometry ro (oddR i) wu (eqU i) k
  exact ⟨fun d => iso.mp (Nat.ModEq.add_right_cancel' 1
      (d.modEq_zero_nat.trans di.modEq_zero_nat.symm)),
    fun h => Nat.modEq_zero_iff_dvd.mp (((iso.mpr h).add_right 1).trans di.modEq_zero_nat)⟩

/-- Transfer the negative congruence on the exponent to a congruence on
the quotient B = (q-1)/(2r). -/
theorem negative_root_congruence {r U k A B : ℕ} (ro : Odd r) (u : 16^r+1=17*U)
    (neg : 17^k ∣ U+1) (edge : 17^k*A = r*B+1) :
    17^(k+1) ∣ 16*18^B+1 := by
  have hp : Fact (Nat.Prime 17) := ⟨by decide⟩
  let t := 17^k
  let n := 17^(k+1)
  have to' : Odd t := (by decide : Odd 17).pow
  have base : n ∣ 16^t+1 := by
    have lte := padicValNat.pow_add_pow (p:=17) (x:=16) (y:=1)
      (by decide : Odd 17) (by decide) (by decide) to'
    rw [one_pow,show 16+1=17 by decide,padicValNat.self (by decide : 1<17)] at lte
    have vt : padicValNat 17 t=k := padicValNat.prime_pow k
    exact (Nat.pow_dvd_iff_le_padicValNat (by decide : 17 ≠ 1) (by positivity)).mpr (by omega)
  have h18 : n ∣ 16^r+18 := by
    obtain ⟨j,ej⟩ := neg
    refine ⟨j,?_⟩
    change 16^r+18=17^(k+1)*j
    rw [pow_succ,Nat.mul_comm (17^k) 17,Nat.mul_assoc,← ej]
    omega
  let g := -(16 : ZMod n)
  have gt : g^t=1 := by
    have z := (ZMod.natCast_eq_zero_iff _ n).mpr base
    push_cast at z
    dsimp [g]
    rw [to'.neg_pow]
    linear_combination -z
  have gr : g^r=18 := by
    have z := (ZMod.natCast_eq_zero_iff _ n).mpr h18
    push_cast at z
    dsimp [g]
    rw [ro.neg_pow]
    linear_combination -z
  have e : g^(r*B+1)=1 := by
    rw [← edge,pow_mul]
    change (g^t)^A=1
    rw [gt,one_pow]
  rw [pow_succ,pow_mul,gr] at e
  apply (ZMod.natCast_eq_zero_iff _ n).mp
  push_cast
  dsimp [g] at e
  linear_combination -e

/-- When the modulus fits below r, an upper bound on the 17-free
successor part A gives an explicit upper bound for r. -/
theorem negative_root_size {r U k A B : ℕ} (ro : Odd r) (u : 16^r+1=17*U)
    (neg : 17^k ∣ U+1) (edge : 17^k*A = r*B+1) (bp : 0<B) (tr : 17^k ≤ r) :
    r ≤ A*(16*18^A+1) := by
  have rp : 0<r := ro.pos
  have tpos : 0 < 17^k := by positivity
  have ba : B ≤ A := by
    by_contra! hab
    have l := Nat.mul_le_mul tr hab.le
    have h := Nat.mul_le_mul_left (17^k) (show A+1≤B by omega)
    have v := Nat.mul_le_mul_right B tr
    rw [Nat.mul_add,Nat.mul_one] at h
    omega
  have d := negative_root_congruence ro u neg edge
  have small := Nat.le_of_dvd (by positivity : 0<16*18^B+1) d
  have tsmall : 17^k ≤ 16*18^A+1 := by
    have p := Nat.pow_le_pow_right (by decide : 0 < 18) ba
    rw [pow_succ] at small
    omega
  have x := Nat.le_mul_of_pos_right r bp
  exact (show r ≤ A*17^k by rw [Nat.mul_comm A,edge]; omega).trans (Nat.mul_le_mul_left A tsmall)

private lemma small_complement_index {r d L u : ℕ} (r1 : 1 < r) (d1 : 1 < d)
    (rd : r ∣ d-1) (prod : d=L*u) (lr : L ∣ r-1) : r ≤ 2*u := by
  obtain ⟨b,hb⟩ := rd
  have bpos : 1 ≤ b := by
    by_contra! e
    have bz : b=0 := by omega
    rw [bz,Nat.mul_zero] at hb
    omega
  have db : d=r*b+1 := by omega
  have lm := (Nat.modEq_iff_dvd' (by omega : 1 ≤ r)).mpr lr
  have md : d ≡ b+1 [MOD L] := by rw [db]; simpa using (lm.symm.mul_right b).add_right 1
  have lb := Nat.modEq_zero_iff_dvd.mp (md.symm.trans (Nat.modEq_zero_iff_dvd.mpr (prod ▸ dvd_mul_right L u)))
  have le := Nat.le_of_dvd (by omega : 0 < b+1) lb
  have w := Nat.mul_le_mul_right u le
  rw [← prod,db] at w
  by_contra! bad
  have z := Nat.mul_le_mul_right b (show 2*u+1 ≤ r by omega)
  have v := Nat.mul_le_mul_left u bpos
  nlinarith only [w,z,v]

private lemma component_complement {n r q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17) (rp : r.Prime) (r2 : r ≠ 2)
    (info : q.Prime ∧ q ∣ n ∧ q ∣ 2^(padicValNat 2 n)+1 ∧ 67 < q ∧
      q%8=1 ∧ orderOf (-(16 : ZMod q)) = r)
    : let d := (q+1)/2
      let u := ordCompl[17] d
      q+1=2*d ∧ r ∣ d-1 ∧ 1 < d ∧ d=17^(d.factorization 17)*u ∧
      u ∣ n ∧ Squarefree u ∧
      ∀ p ∈ u.primeFactors, ¬ p ∣ 2^(padicValNat 2 n)+1 ∧ ¬ p ∣ 17^(n.factorization 17)+1 := by
  obtain ⟨qp,qn,_,big,q8,ord⟩ := info
  let d := (q+1)/2
  have twice : q+1=2*d := by dsimp [d]; omega
  have dOdd := Nat.odd_iff.mpr (by dsimp [d]; omega : d%2=1)
  have mem := Nat.mem_primeFactors.mpr ⟨qp,qn,h.2.ne'⟩
  obtain ⟨_,simple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' rep
  have term := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) mem
  rw [simple q mem (by omega) (by omega),pow_one,Nat.add_comm 1 q,
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at term
  have dq : d ∣ q+1 := twice ▸ dvd_mul_left d 2
  have dn := dOdd.coprime_two_right.dvd_of_dvd_mul_left (dq.trans term)
  let u := ordCompl[17] d
  have ud : u ∣ d := Nat.ordCompl_dvd d 17
  have pr : Nat.Prime 17 := by decide
  have n17 : ¬17 ∣ u := Nat.not_dvd_ordCompl pr (by omega)
  have no2 : ¬ 2 ∣ u := fun e => (show ¬ 2 ∣ d by have := Nat.odd_iff.mp dOdd; omega) (e.trans ud)
  have usq : Squarefree u := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro p pp pd
    rw [← pow_two] at pd
    have pu := (dvd_pow_self p (by decide : 2 ≠ 0)).trans pd
    have e := (rep p).mp ⟨pp,fun e => no2 (e ▸ pu),pd.trans (ud.trans dn)⟩
    exact n17 (e ▸ pu))
  have out (p : ℕ) (hp : p ∈ u.primeFactors) : ¬p ∣ 2^(padicValNat 2 n)+1 ∧ ¬p ∣ 17^(n.factorization 17)+1 := by
    obtain ⟨pp,pu,_⟩ := Nat.mem_primeFactors.mp hp
    have src := successor_sources h rep pp (fun e => no2 (e ▸ pu)) (fun e => n17 (e ▸ pu))
      qp (by omega) (by omega) qn (pu.trans (ud.trans dq))
    exact ⟨src.2.1,src.2.2.1⟩
  have : Fact q.Prime := ⟨qp⟩
  have nz : -(16 : ZMod q) ≠ 0 := by
    rw [neg_ne_zero]
    intro z
    have v := (ZMod.natCast_eq_zero_iff 16 q).mp (by simpa only [Nat.cast_ofNat] using z)
    have := Nat.le_of_dvd (by decide : 0 < 16) v
    omega
  have dv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rw [ord,show q-1 = 2*(d-1) by omega] at dv
  have rr := (rp.dvd_mul.mp dv).resolve_left (fun e => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp e))
  exact ⟨twice,rr,by omega,(Nat.ordProj_mul_ordCompl_eq_self d 17).symm,ud.trans dn,usq,out⟩

private lemma outside_factorial_bound {u n B : ℕ} (nz : n ≠ 0) (un : u ∣ n) (sq : Squarefree u)
    (out : ∀ p ∈ u.primeFactors, ¬ p ∣ 2^(padicValNat 2 n)+1 ∧ ¬ p ∣ 17^(n.factorization 17)+1)
    (cap : ∀ p ∈ n.primeFactors, ¬ p ∣ 2^(padicValNat 2 n)+1 →
      ¬ p ∣ 17^(n.factorization 17)+1 → p ≤ B) : u ≤ B.factorial := by
  have sub : u.primeFactors ⊆ Finset.Ico 1 (B+1) := by
    intro p hp
    obtain ⟨pp,pu,_⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_Ico.mpr ⟨pp.pos,Nat.lt_succ_of_le (cap p
      (Nat.mem_primeFactors.mpr ⟨pp,pu.trans un,nz⟩) (out p hp).1 (out p hp).2)⟩
  apply Nat.le_of_dvd (Nat.factorial_pos B)
  simpa only [Nat.prod_primeFactors_of_squarefree sq,Finset.prod_Ico_id_eq_factorial] using
    Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) sub

/-- If second-generation prime factors are bounded while the exponent grows,
the entire component must approach -1 to increasing 17-adic precision. -/
theorem component_successor_precision {n m r C j : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ea : padicValNat 2 n = 4*m) (mo : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (h5 : 5 ∣ n) (rp : r.Prime) (rd : r ∣ m)
    (cap : ∀ q ∈ ((16^r+1)/17).primeFactors, ordCompl[17] ((q+1)/2) ≤ C)
    (large : max 2 (17^j)*C < r) : 17^(j+2) ∣ 16^r+18 := by
  obtain ⟨U,ue,sq,info⟩ := prime_component h rep ea mo hc h7 h5 rp rd
  rw [ue,Nat.mul_div_cancel_left _ (by decide : 0 < 17)] at cap
  have ro := (Nat.odd_mul.mp ((show ∃ t, m=r*t from rd).choose_spec ▸ mo)).1
  have r2 : r ≠ 2 := by intro t; rw [t] at ro; exact (by decide : ¬ Odd 2) ro
  have low := (Nat.mul_le_mul_right C (le_max_left 2 (17^j))).trans_lt large
  have high := (Nat.mul_le_mul_right C (le_max_right 2 (17^j))).trans_lt large
  let J := (r-1).factorization 17
  have pr : Nat.Prime 17 := by decide
  have all (q : ℕ) (hq : q ∈ U.primeFactors) : 17^(J+1) ∣ q+1 ∧ 17^(j+1) ∣ q+1 := by
    let d := (q+1)/2
    let k := d.factorization 17
    let u := ordCompl[17] d
    obtain ⟨twice,dr,d1,prod,_,_,_⟩ := component_complement h rep rp r2 (info q hq)
    change d=17^k*u at prod
    change q+1=2*d at twice
    change r ∣ d-1 at dr
    change 1 < d at d1
    have ub : u ≤ C := cap q hq
    have split : 17^k ∣ q+1 := (show 17^k ∣ d from prod ▸ dvd_mul_right _ _).trans (twice ▸ dvd_mul_left d 2)
    have jk : J < k := by
      by_contra! bad
      have lr := (pr.pow_dvd_iff_le_factorization (n:=r-1) (by have := rp.one_lt; omega)).mpr bad
      have lim := small_complement_index rp.one_lt d1 dr prod lr
      omega
    have kbig : j < k := by
      by_contra! bad
      have bound := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 17) bad) ub
      have b := Nat.le_of_dvd (by omega : 0 < d-1) dr
      omega
    exact ⟨(Nat.pow_dvd_pow 17 jk).trans split,(Nat.pow_dvd_pow 17 kbig).trans split⟩
  have ult : 1 < U := by
    have f := Nat.pow_le_pow_right (by decide : 0 < 16) rp.two_le
    norm_num at f
    omega
  have val := component_sub_one_val ro rp.one_lt ue
  simp only [← Nat.factorization_def _ pr] at val
  have neg : 17^(J+1) ∣ U+1 := by
    rcases component_uniform_negative sq (fun q hq => (all q hq).1) with pos | neg
    · have dv := (Nat.modEq_iff_dvd' (by omega : 1 ≤ U)).mp pos.symm
      have order := (pr.pow_dvd_iff_le_factorization (by omega : U-1 ≠ 0)).mp dv
      rw [val] at order
      change (r-1).factorization 17+1 ≤ (r-1).factorization 17 at order
      omega
    · exact neg
  have n17 := (dvd_pow_self 17 (by omega : J+1 ≠ 0)).trans neg
  have at_j : 17^(j+1) ∣ U+1 := by
    rcases component_uniform_negative sq (fun q hq => (all q hq).2) with pos | neg'
    · have dv := (dvd_pow_self 17 (by omega : j+1 ≠ 0)).trans ((Nat.modEq_iff_dvd' (by omega : 1 ≤ U)).mp pos.symm)
      omega
    · exact neg'
  have extend := Nat.mul_dvd_mul_left 17 at_j
  rw [show 17^(j+2)=17*17^(j+1) by ring,show 16^r+18=17*(U+1) by omega]
  exact extend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma single_class_mod_289 {r : ℕ} (d : 4913 ∣ 16^r+18) : r%289 = 16 := by
  have per : 16^578 ≡ 1 [MOD 4913] := by decide +kernel
  have v : 16^r ≡ 16^(r%578) [MOD 4913] := calc
    16^r = 16^(578*(r/578)+r%578) := congrArg (16^·) (Nat.div_add_mod r 578).symm
    _ ≡ 16^(r%578) [MOD 4913] := by
      rw [pow_add,pow_mul]
      simpa only [one_pow,one_mul] using (per.pow (r/578)).mul_right (16^(r%578))
  have hit := Nat.modEq_zero_iff_dvd.mp ((v.add_right 18).symm.trans (Nat.modEq_zero_iff_dvd.mpr d))
  have table : ∀ i : Fin 578, 4913 ∣ 16^i.val+18 → i.val%289=16 := by decide +kernel
  have e := table ⟨r%578,Nat.mod_lt r (by decide)⟩ hit
  change r%578%289=16 at e
  omega

/-- Outside the single exceptional residue, one component prime supplies a
squarefree divisor of n of size at least r/17 outside both divisor-sum terms. -/
theorem growing_successor_or_residue {n m r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ea : padicValNat 2 n = 4*m) (mo : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (h5 : 5 ∣ n) (rp : r.Prime) (rd : r ∣ m) :
    r%289=16 ∨ ∃ q ∈ ((16^r+1)/17).primeFactors, ∃ u : ℕ, u ∣ q+1 ∧ u ∣ n ∧
      Squarefree u ∧ r ≤ 17*u ∧
      ∀ p ∈ u.primeFactors, ¬ p ∣ 2^(padicValNat 2 n)+1 ∧ ¬ p ∣ 17^(n.factorization 17)+1 := by
  by_cases res : r%289=16
  · exact Or.inl res
  right
  have find : ∃ q ∈ ((16^r+1)/17).primeFactors, r ≤ 17* (ordCompl[17] ((q+1)/2)) := by
    by_contra! no
    apply res
    apply single_class_mod_289
    apply component_successor_precision (j:=1) (C:=(r-1)/17) h rep ea mo hc h7 h5 rp rd
    · intro q hq
      have := no q hq
      omega
    · have := rp.pos
      change 17*((r-1)/17) < r
      omega
  obtain ⟨q,hq,big⟩ := find
  obtain ⟨U,ue,_,info⟩ := prime_component h rep ea mo hc h7 h5 rp rd
  have equ : (16^r+1)/17=U := by rw [ue,Nat.mul_div_cancel_left _ (by decide : 0 < 17)]
  have ro := (Nat.odd_mul.mp ((show ∃ t, m=r*t from rd).choose_spec ▸ mo)).1
  have r2 : r ≠ 2 := by intro t; rw [t] at ro; exact (by decide : ¬ Odd 2) ro
  obtain ⟨twice,_,_,_,un,sq,out⟩ := component_complement h rep rp r2 (info q (equ ▸ hq))
  let d := (q+1)/2
  have du : d ∣ q+1 := twice ▸ dvd_mul_left d 2
  exact ⟨q,hq,ordCompl[17] d,(Nat.ordCompl_dvd d 17).trans du,un,sq,big,out⟩

/-- With a bound on prime factors outside the two divisor-sum terms,
all sufficiently large prime divisors of m occupy one class modulo 289. -/
theorem exponent_residue_of_bounded_successors {n m r B : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ea : padicValNat 2 n = 4*m) (mo : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (h5 : 5 ∣ n) (rp : r.Prime) (rd : r ∣ m)
    (cap : ∀ p ∈ n.primeFactors, ¬ p ∣ 2^(padicValNat 2 n)+1 →
      ¬ p ∣ 17^(n.factorization 17)+1 → p ≤ B) : r ≤ 17*B.factorial ∨ r%289=16 := by
  rcases growing_successor_or_residue h rep ea mo hc h7 h5 rp rd with res | ⟨q,_,u,_,un,sq,lb,out⟩
  · exact Or.inr res
  · exact Or.inl (lb.trans (Nat.mul_le_mul_left _ (outside_factorial_bound h.2.ne' un sq out cap)))

/-- With a cap on the prime factors outside both divisor-sum terms, the
17-free part of every component successor is bounded by a factorial. -/
theorem capped_component_successor {n m r B : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ea : padicValNat 2 n = 4*m) (mo : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (h5 : 5 ∣ n) (rp : r.Prime) (rd : r ∣ m)
    (cap : ∀ p ∈ n.primeFactors, ¬ p ∣ 2^(padicValNat 2 n)+1 →
      ¬ p ∣ 17^(n.factorization 17)+1 → p ≤ B) :
    ∀ q ∈ ((16^r+1)/17).primeFactors, ordCompl[17] ((q+1)/2) ≤ B.factorial := by
  obtain ⟨U,ue,_,info⟩ := prime_component h rep ea mo hc h7 h5 rp rd
  rw [ue,Nat.mul_div_cancel_left _ (by decide : 0 < 17)]
  have ro := (Nat.odd_mul.mp ((show ∃ t, m=r*t from rd).choose_spec ▸ mo)).1
  have r2 : r ≠ 2 := by intro e; rw [e] at ro; exact (by decide : ¬ Odd 2) ro
  intro q hq
  obtain ⟨_,_,_,_,un,sq,out⟩ := component_complement h rep rp r2 (info q hq)
  exact outside_factorial_bound h.2.ne' un sq out cap

/-- Above a threshold depending only on the 17-free successor parts, at
most one exponent survives in each interval [17^j, 17^(j+1)). The choice
of that exponent is independent of the unitary perfect number and the cap. -/
theorem one_candidate_per_interval (j : ℕ) :
    ∃ b < 17^(j+1), ∀ {n m r C : ℕ}, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17) →
    padicValNat 2 n = 4*m → Odd m → (padicValNat 2 n).Coprime 4849845 →
    7 ∣ n → 5 ∣ n → r.Prime → r ∣ m →
    (∀ q ∈ ((16^r+1)/17).primeFactors, ordCompl[17] ((q+1)/2) ≤ C) →
    C*(16*18^C+1) < r → 17^j ≤ r → r < 17^(j+1) → r=b := by
  classical
  obtain ⟨z,_,cls⟩ := negative_component_class (j+1)
  refine ⟨z%17^(j+1),Nat.mod_lt _ (by positivity),?_⟩
  intro n m r C h rep ea mo hc h7 h5 rp rd cap large lower upper
  obtain ⟨U,ue,sq,info⟩ := prime_component h rep ea mo hc h7 h5 rp rd
  rw [ue,Nat.mul_div_cancel_left _ (by decide : 0 < 17)] at cap
  have ro := (Nat.odd_mul.mp ((show ∃ t, m=r*t from rd).choose_spec ▸ mo)).1
  have r2 : r ≠ 2 := by intro e; rw [e] at ro; exact (by decide : ¬ Odd 2) ro
  have Ubig : 1 < U := by
    have v := Nat.pow_le_pow_right (by decide : 0 < 16) rp.two_le
    norm_num at v
    omega
  let exp := fun q : ℕ => ((q+1)/2).factorization 17
  have nonempty : ∃ k : ℕ, ∃ q ∈ U.primeFactors, exp q=k := by
    refine ⟨_,U.minFac,Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd U,by omega⟩,rfl⟩
  let k := Nat.find nonempty
  obtain ⟨q,hq,ek⟩ := Nat.find_spec nonempty
  change exp q=k at ek
  have all (p : ℕ) (hp : p ∈ U.primeFactors) : 17^k ∣ p+1 := by
    have le : k ≤ exp p := Nat.find_min' nonempty ⟨p,hp,rfl⟩
    obtain ⟨twice,_,_,prod,_,_,_⟩ := component_complement h rep rp r2 (info p hp)
    let d := (p+1)/2
    have dv : 17^(exp p) ∣ d := Nat.ordProj_dvd d 17
    exact ((Nat.pow_dvd_pow 17 le).trans dv).trans (twice ▸ dvd_mul_left d 2)
  let d := (q+1)/2
  let A := ordCompl[17] d
  have ac : A ≤ C := cap q hq
  obtain ⟨twice,dr,d1,prod,_,_,_⟩ := component_complement h rep rp r2 (info q hq)
  change r ∣ d-1 at dr
  change 1 < d at d1
  change d=17^(exp q)*A at prod
  rw [ek] at prod
  have v := component_sub_one_val ro rp.one_lt ue
  have pr : Nat.Prime 17 := by decide
  simp only [← Nat.factorization_def _ pr] at v
  have neg : 17^k ∣ U+1 := by
    rcases component_uniform_negative sq all with pos | neg
    · have dv := (Nat.modEq_iff_dvd' (by omega : 1 ≤ U)).mp pos.symm
      have le := (pr.pow_dvd_iff_le_factorization (by omega : U-1 ≠ 0)).mp dv
      rw [v] at le
      have lr := (pr.pow_dvd_iff_le_factorization (by have := rp.one_lt; omega : r-1 ≠ 0)).mpr le
      have bound := small_complement_index rp.one_lt d1 dr prod lr
      have e := pow_pos (by decide : 0 < 18) C
      have ac' := Nat.mul_le_mul_left C (show 2 ≤ 16*18^C+1 by omega)
      omega
    · exact neg
  obtain ⟨w,hw⟩ := dr
  have eq : 17^k*A=r*w+1 := by omega
  have wp : 0<w := by by_contra! bad; rw [show w=0 by omega,Nat.mul_zero] at hw; omega
  have big : r < 17^k := by
    by_contra! small
    have ly := negative_root_size ro ue neg eq wp small
    have mono := Nat.pow_le_pow_right (by decide : 0 < 18) ac
    have bd := Nat.mul_le_mul ac (show 16*18^A+1 ≤ 16*18^C+1 by omega)
    omega
  have jk : j < k := by
    by_contra! bad
    have w := Nat.pow_le_pow_right (by decide : 0 < 17) bad
    omega
  have eqr := (cls ro ue).mp ((Nat.pow_dvd_pow 17 jk).trans neg)
  rwa [Nat.ModEq,Nat.mod_eq_of_lt upper] at eqr

/-- A finite cutoff for the harmonic sum over a set of distinct positive integers. -/
private lemma harmonic_capped (S : Finset ℕ) (pos : ∀ k ∈ S, 0 < k) :
    (∑ k ∈ S, (1 / (k:ℚ))) ≤ S.card / (65:ℚ) + 19/5 := by
  classical
  let F := fun k : ℕ => if k ≤ 64 then (1 / (k:ℚ) - 1/65) else 0
  have bound : (∑ k ∈ S, F k) ≤ 19/5 := by
    let A := S.filter (fun k => k ≤ 64)
    have sub : A ⊆ Finset.Icc 1 64 := fun k hk =>
      Finset.mem_Icc.mpr ⟨pos k (Finset.mem_filter.mp hk).1,(Finset.mem_filter.mp hk).2⟩
    have only : (∑ k ∈ S, F k) = ∑ k ∈ A, (1/(k:ℚ)-1/65) := by
      rw [Finset.sum_filter]
    rw [only]
    apply (Finset.sum_le_sum_of_subset_of_nonneg sub ?_).trans
      (show (∑ k ∈ Finset.Icc (1:ℕ) 64, (1/(k:ℚ)-1/65)) ≤ 19/5 by decide +kernel)
    intro k hk _
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hk
    have pk : (0 : ℚ) < k := by exact_mod_cast lo
    have hk' : (k:ℚ) ≤ 65 := by exact_mod_cast (show k ≤ 65 by omega)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le pk hk')
  calc
    _ ≤ ∑ k ∈ S, (1 / (65:ℚ) + F k) := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases small : k ≤ 64
      · simp [F,small]
      · simp only [F,small,if_false,add_zero]
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 65 ≤ k by omega))
    _ ≤ _ := by rw [Finset.sum_add_distrib]; simpa [div_eq_mul_inv] using
        (add_le_add_left bound ((S.card:ℚ)/65))

/-- A finite Euler product with nonnegative terms is at most the reciprocal
of one minus their sum whenever that sum is below one. -/
private lemma euler_reciprocal (S : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ i, 0 ≤ f i) :
    (1-∑ i ∈ S, f i) * (∏ i ∈ S, (1+f i)) ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S na ih =>
    rw [Finset.sum_insert na,Finset.prod_insert na]
    have sumNN := Finset.sum_nonneg (fun i (_ : i∈S) => hf i)
    have pos : 0 ≤ ∏ i ∈ S, (1+f i) := Finset.prod_nonneg (fun i _ => by linarith [hf i])
    have step : (1-(f a+∑ i ∈ S,f i))*(1+f a) ≤ 1-∑ i ∈ S,f i := by
      nlinarith [mul_nonneg (hf a) sumNN, sq_nonneg (f a)]
    exact (le_of_eq (mul_assoc _ _ _).symm).trans ((mul_le_mul_of_nonneg_right step pos).trans ih)

/-- The whole squarefree prime-exponent component contributes at most
1500/1499 to unitary abundancy. -/
theorem seed_component_abundancy {m U : ℕ} (hm : 353 ≤ m) (eq : 16^m+1=17*U)
    (sq : Squarefree U) (spacing : ∀ q ∈ U.primeFactors, 24*m ∣ q-1) :
    (∑ q ∈ U.primeFactors, (1/(q:ℚ))) ≤ 1/1500 ∧
    (∏ q ∈ U.primeFactors, (1+1/(q:ℚ))) ≤ 1500/1499 := by
  classical
  let S := U.primeFactors
  let K := fun q : ℕ => (q-1)/(24*m)
  have form (q : ℕ) (hq : q∈S) : q = 24*m*K q+1 ∧ 0<K q := by
    have lo := (Nat.prime_of_mem_primeFactors hq).two_le
    have d := Nat.div_mul_cancel (spacing q hq)
    change K q * (24*m) = q-1 at d
    rw [Nat.mul_comm] at d
    exact ⟨by omega, Nat.pos_of_ne_zero (by intro z; rw [z,mul_zero] at d; omega)⟩
  have inj : Set.InjOn K S := fun a ha b hb h => (form a ha).1.trans (h ▸ (form b hb).1.symm)
  have count : 3*S.card ≤ m := by
    have low : (2^12)^S.card ≤ U := calc
      _ = ∏ _q ∈ S, 2^12 := by simp
      _ ≤ ∏ q ∈ S,q := Finset.prod_le_prod' (fun q hq => by
        obtain ⟨e,p⟩ := form q hq
        have l := Nat.le_mul_of_pos_right (24*m) p
        norm_num
        omega)
      _ = U := Nat.prod_primeFactors_of_squarefree sq
    have compare (x y : ℕ) (e : x+1=17*y) : y ≤ x := by omega
    have uq := compare (16^m) U eq
    have e : (2:ℕ)^(12*S.card) ≤ 2^(4*m) := by
      simpa only [pow_mul, show (2:ℕ)^4 = 16 by decide] using low.trans uq
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp e
    omega
  let T := S.image K
  have pos (k : ℕ) (hk : k ∈ T) : 0<k := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hk
    exact (form q hq).2
  have card : T.card = S.card := Finset.card_image_of_injOn inj
  have mass : (24*(m:ℚ))*(∑ q ∈ S, 1/(q:ℚ)) ≤ (T.card:ℚ)/65 + 19/5 := calc
    _ = ∑ q ∈ S, (24*(m:ℚ))/(q:ℚ) := by simp [Finset.mul_sum,div_eq_mul_inv]
    _ ≤ ∑ q ∈ S, 1/(K q:ℚ) := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨e,kpos⟩ := form q hq
      have kp : (0:ℚ)<K q := by exact_mod_cast kpos
      have qp : (0:ℚ)<q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
      apply (div_le_div_iff₀ qp kp).mpr
      exact_mod_cast (show 24*m*K q ≤ 1*q by omega)
    _ = ∑ k ∈ T, 1/(k:ℚ) := (Finset.sum_image (f := fun k : ℕ => 1/(k:ℚ)) inj).symm
    _ ≤ _ := harmonic_capped T pos
  rw [card] at mass
  have cr : 3*(S.card:ℚ) ≤ m := by exact_mod_cast count
  have mr : (353:ℚ) ≤ m := by exact_mod_cast hm
  let v := ∑ q ∈ S, 1/(q:ℚ)
  change 24*(m:ℚ)*v ≤ _ at mass
  have limit : v ≤ 1/1500 := by
    by_contra! vbig
    have mp : (0:ℚ) < m := by linarith
    have vp : 0 < v - 1/1500 := by linarith
    nlinarith [mul_pos mp vp]
  refine ⟨limit,?_⟩
  have hprod := euler_reciprocal S (fun q => 1/(q:ℚ)) (fun q => by positivity)
  let B := ∏ q ∈ S, (1+1/(q:ℚ))
  change (1-v)*B ≤ 1 at hprod
  have bpos : 0 ≤ B := by dsimp [B]; positivity
  change B ≤ 1500/1499
  nlinarith [mul_nonneg (show 0 ≤ 1/1500-v by linarith) bpos]

/-- After the prime-exponent component and the fixed simple core are removed,
the remaining primes have more abundancy than the factor 67 alone, by at
least a factor 50001/50000. -/
theorem abundance_outside_component {a e U : ℕ} {P : Finset ℕ}
    (ha : 20 ≤ a) (he : 6 ≤ e)
    (bal : (1+1/(2:ℚ)^a)*(1+1/(17:ℚ)^e)*(∏ p ∈ P, (1+1/(p:ℚ))) = 2)
    (core : ({3,5,7,13} : Finset ℕ) ⊆ P)
    (sub : U.primeFactors ⊆ P \ {3,5,7,13})
    (seed : (∏ q ∈ U.primeFactors, (1+1/(q:ℚ))) ≤ 1500/1499) :
    (68/67:ℚ)*(50001/50000) < ∏ q ∈ (P \ {3,5,7,13}) \ U.primeFactors, (1+1/(q:ℚ)) := by
  classical
  let C : Finset ℕ := {3,5,7,13}
  let w := fun q : ℕ => 1+1/(q:ℚ)
  let Z := ∏ q ∈ (P \ C) \ U.primeFactors, w q
  let Y := ∏ q ∈ U.primeFactors, w q
  have gc : (∏ p ∈ C, w p) = 128/65 := by decide +kernel
  rw [← Finset.prod_sdiff (f := w) core, ← Finset.prod_sdiff (f := w) sub] at bal
  change (1+1/(2:ℚ)^a)*(1+1/(17:ℚ)^e)*(Z*Y*(∏ p ∈ C, w p))=2 at bal
  rw [gc] at bal
  have sa : 1+1/(2:ℚ)^a ≤ 1+1/(2:ℚ)^20 := by
    apply add_le_add_right <| one_div_le_one_div_of_le (by positivity) _
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) ha
  have se : 1+1/(17:ℚ)^e ≤ 1+1/(17:ℚ)^6 := by
    apply add_le_add_right <| one_div_le_one_div_of_le (by positivity) _
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<17) he
  change (68/67:ℚ)*(50001/50000) < Z
  by_contra! small
  have nn (t : Finset ℕ) : 0 ≤ ∏ p ∈ t, w p := by dsimp [w]; positivity
  have bad := mul_le_mul (mul_le_mul sa se (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul small seed (nn _) (by positivity)) (by norm_num : 0 ≤ (128/65:ℚ)))
    (mul_nonneg (mul_nonneg (nn _) (nn _)) (by norm_num)) (by positivity)
  change _ ≤ (1+1/(2:ℚ)^20)*(1+1/(17:ℚ)^6)*((68/67*(50001/50000))*(1500/1499)*(128/65)) at bad
  rw [bal] at bad
  norm_num at bad

/-- A large selected prime costs too little abundancy to be one of only two
remaining primes. -/
theorem three_primes_from_residual_abundancy {T : Finset ℕ} {p : ℕ} (hp : p ∈ T)
    (big : 50000 ≤ p) (gap : ∀ q ∈ T, 67 ≤ q)
    (mass : (68/67:ℚ)*(50001/50000) < ∏ q ∈ T, (1+1/(q:ℚ))) :
    3 ≤ T.card := by
  classical
  by_contra! few
  have c := Finset.card_erase_add_one hp
  have d : (T.erase p).card ≤ 1 := by omega
  let w := fun q : ℕ => 1+1/(q:ℚ)
  have e : (∏ q ∈ T.erase p, w q) ≤ 68/67 := calc
    _ ≤ ∏ _q ∈ T.erase p, (68/67:ℚ) := by
      apply Finset.prod_le_prod (fun i _ => by dsimp [w]; positivity)
      intro q hq
      have v : (67:ℚ) ≤ q := by exact_mod_cast gap q (Finset.mem_erase.mp hq).2
      have h := one_div_le_one_div_of_le (by norm_num : 0 < (67:ℚ)) v
      dsimp [w]
      linarith
    _ ≤ _ := by
      rw [Finset.prod_const]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp d with h | h <;> rw [h] <;> norm_num
  have z : w p ≤ 50001/50000 := by
    have v : (50000:ℚ) ≤ p := by exact_mod_cast big
    have h := one_div_le_one_div_of_le (by norm_num : 0 < (50000:ℚ)) v
    dsimp [w]
    linarith
  rw [← Finset.prod_erase_mul T w hp] at mass
  exact (not_lt_of_ge (mul_le_mul e z (by dsimp [w]; positivity) (by norm_num))) mass

set_option maxHeartbeats 700000 in
/-- In the 5, 7, 13 branch with prime odd exponent m, removing the full
component (16^m+1)/17 and the fixed simple primes leaves strictly more
unitary abundancy than the factor 67 alone can supply. -/
theorem prime_exponent_residual_abundancy {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ea : padicValNat 2 n = 4*m) (mo : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (he : 6 ≤ n.factorization 17) (h7 : 7 ∣ n) (h5 : 5 ∣ n) (h13 : 13 ∣ n) (mp : m.Prime) :
    let U : ℕ := (16^m+1)/17
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({17} : Finset ℕ))
    (∑ q ∈ U.primeFactors, (1/(Nat.cast q:ℚ))) ≤ 1/1500 ∧
    (∏ q ∈ U.primeFactors, (1+1/(Nat.cast q:ℚ))) ≤ 1500/1499 ∧
    (68/67:ℚ)*(50001/50000) < ∏ q ∈ (P \ {3,5,7,13}) \ U.primeFactors, (1+1/(Nat.cast q:ℚ)) := by
  classical
  have mlo := odd_prime_divisor_lower_353 h rep ea mo hc h7 (Or.inl h5) m mp dvd_rfl
  obtain ⟨U,eq,sq,info⟩ := prime_component h rep ea mo hc h7 h5 mp dvd_rfl
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({17} : Finset ℕ))
  have mem (p : ℕ) (pr : p.Prime) (np2 : p ≠ 2) (np17 : p ≠ 17) (pn : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨np2,Nat.mem_primeFactors.mpr ⟨pr,pn,h.2.ne'⟩⟩,
      by simpa using np17⟩
  have om := Nat.odd_iff.mp mo
  obtain ⟨_,_,close,reject⟩ := arithmetic_context h rep (by omega) h7 (Or.inl h5)
  have sp (q : ℕ) (hq : q ∈ U.primeFactors) : 24*m ∣ q-1 := by
    obtain ⟨qp,qn,_,big,q8,ord⟩ := info q hq
    let : Fact q.Prime := ⟨qp⟩
    have nd : ¬ q ∣ 16 := fun d => by have := Nat.le_of_dvd (by decide : 0<16) d; omega
    have zn : (-(16:ZMod q)) ≠ 0 := neg_ne_zero.mpr (by
      exact_mod_cast (show ((16:ℕ) : ZMod q) ≠ 0 from fun v => nd ((ZMod.natCast_eq_zero_iff _ _).mp v)))
    have omd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one zn)
    rw [ord] at omd
    have neg := reject q qp (by omega) (by omega) (by omega) (by omega) qn
    have nod : ¬ 3 ∣ q := fun d => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp d; omega
    have d3 : 3 ∣ q-1 := by omega
    have d8 : 8 ∣ q-1 := by omega
    have cop : Nat.Coprime 24 m := (mp.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by decide : 0<24) d; omega)).symm
    exact cop.mul_dvd_of_dvd_of_dvd ((by decide : Nat.Coprime 3 8).mul_dvd_of_dvd_of_dvd d3 d8) omd
  have bounds := seed_component_abundancy mlo eq sq sp
  have sub : U.primeFactors ⊆ P \ {3,5,7,13} := by
    intro q hq
    obtain ⟨qp,qn,_,big,_,_⟩ := info q hq
    apply Finset.mem_sdiff.mpr
    exact ⟨mem q qp (by omega) (by omega) qn,by simp; omega⟩
  have three := close 3 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h5 (by decide)
  have core : ({3,5,7,13}:Finset ℕ) ⊆ P := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact mem 3 (by decide) (by decide) (by decide) three
    · exact mem 5 (by decide) (by decide) (by decide) h5
    · exact mem 7 (by decide) (by decide) (by decide) h7
    · exact mem 13 (by decide) (by decide) (by decide) h13
  obtain ⟨zn,simple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' rep
  obtain ⟨hP,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 17),zn,h.2.ne'⟩) (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at E
  have b := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.balance_q hP
    (by positivity : 0<17^n.factorization 17) E
  have seedRatio : ((1+17^n.factorization 17:ℕ):ℚ)/(17^n.factorization 17:ℕ) =
      1+1/(17:ℚ)^n.factorization 17 := by push_cast; field_simp; ring
  rw [seedRatio] at b
  have res := abundance_outside_component (by omega : 20 ≤ padicValNat 2 n) he b core sub bounds.2
  rw [eq,Nat.mul_div_cancel_left _ (by decide : 0<17)]
  exact ⟨bounds.1,bounds.2,res⟩

/-- A selected large prime of the 17-term, as in the repeated-17 witness
theorem, forces two further residual primes after the entire 2-term is removed. -/
theorem three_outside_prime_exponent_component {n m p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ t, t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n ↔ t = 17)
    (ea : padicValNat 2 n = 4*m) (mo : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (he : 6 ≤ n.factorization 17) (h7 : 7 ∣ n) (h5 : 5 ∣ n) (h13 : 13 ∣ n) (mp : m.Prime)
    (gap : ∀ t ∈ n.primeFactors, t ∉ ({2,3,5,7,13,17}:Finset ℕ) → 64 < t)
    (pp : p.Prime) (big : 50000 ≤ p) (pd : p ∣ 17^n.factorization 17+1) (pn : p ∣ n) :
    let U : ℕ := (16^m+1)/17
    let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({17} : Finset ℕ))
    3 ≤ ((P \ {3,5,7,13}) \ U.primeFactors).card := by
  classical
  let U : ℕ := (16^m+1)/17
  let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({17} : Finset ℕ))
  let T := (P \ {3,5,7,13}) \ U.primeFactors
  have mass := (prime_exponent_residual_abundancy h rep ea mo hc he h7 h5 h13 mp).2.2
  have root : U ∣ 2^(padicValNat 2 n)+1 := by
    rw [ea,pow_mul]
    exact Nat.div_dvd_of_dvd (by simpa using mo.nat_add_dvd_pow_add_pow 16 1 : 17 ∣ 16^m+1)
  have cp := coprime_two_and_seventeen h rep (by have := mp.pos; omega)
  have inP : p ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨by omega,Nat.mem_primeFactors.mpr ⟨pp,pn,h.2.ne'⟩⟩,by simp; omega⟩
  have pr : p ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨inP,by simp; omega⟩,
    fun pu => pp.coprime_iff_not_dvd.mp (cp.coprime_dvd_left ((Nat.dvd_of_mem_primeFactors pu).trans root)) pd⟩
  apply three_primes_from_residual_abundancy pr big _ mass
  intro q hq
  obtain ⟨inP,off⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq).1
  obtain ⟨m2,n17⟩ := Finset.mem_filter.mp inP
  obtain ⟨n2,qn⟩ := Finset.mem_erase.mp m2
  have neq : q ≠ 17 := by simpa using n17
  have out : q ∉ ({2,3,5,7,13,17}:Finset ℕ) := by simpa [n2,neq] using off
  have lo := gap q qn out
  have qp := Nat.prime_of_mem_primeFactors qn
  by_contra! small
  rcases (show q=65 ∨ q=66 by omega) with rfl | rfl <;> revert qp <;> decide

private def ordinaryPrimes (n : ℕ) := (n.primeFactors.erase 2).erase 17

private lemma ordinary_mem {n p : ℕ} (hp : p ∈ ordinaryPrimes n) :
    p.Prime ∧ p ≠ 2 ∧ p ≠ 17 ∧ p ∣ n := by
  obtain ⟨ne17,rest⟩ := Finset.mem_erase.mp hp
  obtain ⟨ne2,mem⟩ := Finset.mem_erase.mp rest
  exact ⟨Nat.prime_of_mem_primeFactors mem,ne2,ne17,Nat.dvd_of_mem_primeFactors mem⟩

private lemma valuation_product (P : Finset ℕ) {p : ℕ} {f : ℕ → ℕ}
    (nz : ∀ q ∈ P, f q ≠ 0) : (∏ q ∈ P, f q).factorization p = ∑ q ∈ P, (f q).factorization p := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert q T hq ih =>
    have sub := fun t ht => nz t (Finset.mem_insert_of_mem ht)
    rw [Finset.prod_insert hq,Finset.sum_insert hq,Nat.factorization_mul
      (nz _ (Finset.mem_insert_self ..)) (Finset.prod_ne_zero_iff.mpr sub),Finsupp.add_apply,ih sub]

private lemma kernel_exponent_sums {n a e : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ae : padicValNat 2 n=a) (ee : n.factorization 17=e)
    (pos : 0<a) (ep : 0<e) :
    a = ∑ q ∈ ordinaryPrimes n, (q+1).factorization 2 ∧
    (∑ q ∈ ordinaryPrimes n, (q+1).factorization 17) ≤ e ∧
    e ≤ a+1+∑ q ∈ ordinaryPrimes n, (q+1).factorization 17 := by
  classical
  let P := ordinaryPrimes n
  have pr : Nat.Prime 17 := by decide
  obtain ⟨zn,simple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' rep
  obtain ⟨_,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨pr,zn,h.2.ne'⟩) (by decide) simple
  have setEq : (n.primeFactors.erase 2).filter (fun t => t ∉ ({17} : Finset ℕ))=P := by
    ext t; simp [P,ordinaryPrimes,and_comm]
  rw [setEq,Nat.factorization_def n Nat.prime_two,ae,ee] at E
  have pn := fun q (hq : q ∈ P) => (ordinary_mem hq).1.ne_zero
  have prodNZ := Finset.prod_ne_zero_iff.mpr pn
  have en : (∏ q ∈ P, (q+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _)
  have exp_sum (p : ℕ) (p2 : p=2 ∨ p=17) :
      (2^a+1).factorization p+(1+17^e).factorization p+ (∑ q ∈ P, (q+1).factorization p) =
      (a+1)*(2:ℕ).factorization p + e*(17:ℕ).factorization p := by
    have v := congrArg (fun t : ℕ => t.factorization p) E
    rw [Nat.factorization_mul (by positivity) en,Nat.factorization_mul (by positivity : 2^a+1≠0) (by positivity),
      Nat.factorization_mul (by positivity) prodNZ,Nat.factorization_mul (by positivity : 2^(a+1)≠0) (by positivity),
      Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply,
      valuation_product P (fun _ _ => Nat.succ_ne_zero _),valuation_product P pn] at v
    have z : (∑ x ∈ P, x.factorization p)=0 := Finset.sum_eq_zero (fun q hq => by
      obtain ⟨qp,q2,q17,_⟩ := ordinary_mem hq
      have ne : q≠p := by rcases p2 with rfl | rfl <;> assumption
      simp [qp.factorization,ne])
    simpa [z,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] using v
  have seed17 : (2^a+1).factorization 17 ≤ a+1 := by
    have v := Nat.le_of_dvd (by positivity : 0 < 2^a+1) (Nat.ordProj_dvd (2^a+1) 17)
    change 17^((2^a+1).factorization 17) ≤ 2^a+1 at v
    have sub := Nat.pow_le_pow_left (by decide : 2 ≤ 17) ((2^a+1).factorization 17)
    have cmp : 2^((2^a+1).factorization 17) ≤ 2^(a+1) := by
      rw [pow_succ]
      have := Nat.two_pow_pos a
      omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp cmp
  have seed2 := Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ 2^a+1 by have := dvd_pow_self 2 pos.ne'; omega)
  have se17 := Nat.factorization_eq_zero_of_not_dvd (show ¬17 ∣ 1+17^e by have := dvd_pow_self 17 ep.ne'; omega)
  have md := (show 17 ≡ 1 [MOD 4] by decide).pow e
  have rem : (17^e)%4=1 := by simpa [Nat.ModEq] using md
  have se2 : (1+17^e).factorization 2 = 1 := by
    have lo := (Nat.prime_two.dvd_iff_one_le_factorization (by positivity : 1+17^e≠0)).mp (by omega)
    have hi : ¬ 2 ≤ (1+17^e).factorization 2 := fun t => (show ¬4 ∣ 1+17^e by omega)
      ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 1+17^e≠0)).mpr t)
    omega
  have z := exp_sum 2 (Or.inl rfl)
  have y := exp_sum 17 (Or.inr rfl)
  rw [se17] at y
  rw [seed2,se2] at z
  norm_num [Nat.prime_two.factorization,pr.factorization,Finsupp.single_apply] at z y
  exact ⟨by change a=∑q ∈ P, (q+1).factorization 2; omega,by change (∑q ∈ P, (q+1).factorization 17)≤e; omega,
    by change e≤a+1+∑q ∈ P, (q+1).factorization 17; omega⟩

private lemma root_mod_four {a e p : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (ae : Even a) (ee : Even e)
    (root : p ∣ 2^a+1 ∨ p ∣ 17^e+1) : p%4=1 := by
  have mod4 {x : ℕ} (d : p ∣ x^2+1) : p%4=1 := by
    obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt (n:=1) pp p2 d
    omega
  rcases root with d | d
  · obtain ⟨z,eq⟩ := ae
    apply mod4 (x:=2^z)
    rwa [←pow_mul,show z*2=a by omega]
  · obtain ⟨z,eq⟩ := ee
    apply mod4 (x:=17^z)
    rwa [←pow_mul,show z*2=e by omega]

private lemma large_ordinary_shape {n a e B : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ae : padicValNat 2 n=a) (ee : n.factorization 17=e) (av : Even a) (ev : Even e)
    (cap : ∀ p ∈ n.primeFactors, ¬ p ∣ 2^(padicValNat 2 n)+1 →
      ¬ p ∣ 17^(n.factorization 17)+1 → p ≤ B) {q : ℕ} (hq : q ∈ ordinaryPrimes n) (big : B<q) :
    let d := (q+1)/2
    let u := ordCompl[17] d
    (q+1).factorization 2=1 ∧ 0<u ∧ u≤B.factorial ∧ q+1=2*u*17^((q+1).factorization 17) ∧
    u ∣ d ∧ ¬ 2 ∣ u ∧ ¬ 17 ∣ u := by
  obtain ⟨qp,q2,q17,qn⟩ := ordinary_mem hq
  have mem := Nat.mem_primeFactors.mpr ⟨qp,qn,h.2.ne'⟩
  have root : q ∣ 2^a+1 ∨ q ∣ 17^e+1 := by
    by_contra! neg
    rw [← ae,← ee] at neg
    exact big.not_ge (cap q mem neg.1 neg.2)
  have q4 := root_mod_four qp q2 av ev root
  let d := (q+1)/2
  let u := ordCompl[17] d
  have qpos := qp.two_le
  have twice : q+1=2*d := by dsimp [d]; omega
  have dp : 0 < d := by omega
  have dOdd : Odd d := Nat.odd_iff.mpr (by dsimp [d]; omega)
  have ud : u ∣ d := Nat.ordCompl_dvd d 17
  have dq : d ∣ q+1 := twice ▸ dvd_mul_left d 2
  have n17 : ¬ 17 ∣ u := Nat.not_dvd_ordCompl (by decide : Nat.Prime 17) dp.ne'
  have d2 : ¬ 2 ∣ d := by have := Nat.odd_iff.mp dOdd; omega
  have no2 : ¬ 2 ∣ u := fun e => d2 (e.trans ud)
  obtain ⟨_,simple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' rep
  have term := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) mem
  rw [simple q mem q2 q17,pow_one,Nat.add_comm 1 q,OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at term
  have dn := dOdd.coprime_two_right.dvd_of_dvd_mul_left (dq.trans term)
  have usq : Squarefree u := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro p pp pd
    rw [← pow_two] at pd
    have pu := (dvd_pow_self p (by decide : 2 ≠ 0)).trans pd
    have e := (rep p).mp ⟨pp,fun e => no2 (e ▸ pu),pd.trans (ud.trans dn)⟩
    exact n17 (e ▸ pu))
  have out (p : ℕ) (hp : p ∈ u.primeFactors) := by
    obtain ⟨pp,pu,_⟩ := Nat.mem_primeFactors.mp hp
    have src := successor_sources h rep pp (fun e => no2 (e ▸ pu)) (fun e => n17 (e ▸ pu))
      qp q2 q17 qn (pu.trans (ud.trans dq))
    exact And.intro src.2.1 src.2.2.1
  have v17 : (q+1).factorization 17 = d.factorization 17 := by
    rw [twice,Nat.factorization_mul (by decide : 2≠0) dp.ne',Finsupp.add_apply]
    norm_num [Nat.prime_two.factorization,Finsupp.single_apply]
  have v2 : (q+1).factorization 2=1 := by
    rw [twice,Nat.factorization_mul (by decide : 2≠0) dp.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd d2]
    simp [Nat.prime_two.factorization]
  have eq := Nat.ordProj_mul_ordCompl_eq_self d 17
  change 17^(d.factorization 17)*u=d at eq
  refine ⟨v2,Nat.ordCompl_pos _ dp.ne',outside_factorial_bound h.2.ne' (ud.trans dn) usq out cap,?_,ud,no2,n17⟩
  change q+1=2*u*17^((q+1).factorization 17)
  calc
    q+1=2*d := twice
    _ = 2*(17^d.factorization 17*u) := congrArg (2*·) eq.symm
    _ = 2*u*17^((q+1).factorization 17) := by rw [v17]; ring

/-- The sum of 17-adic valuations contributed by simple primes in the
2-term is at most one more than the exponent of 2. -/
theorem two_seed_valuation_budget {a : ℕ} {S : Finset ℕ} (v : ℕ → ℕ)
    (small : ∀ q ∈ S, 17^(v q) ≤ q) (seed : (∏ q ∈ S,q) ≤ 2^a+1) :
    (∑ q ∈ S, v q) ≤ a+1 := by
  have powers : (2:ℕ)^(∑ q ∈ S, v q) ≤ 2^(a+1) := calc
    _ ≤ 17^(∑ q ∈ S, v q) := Nat.pow_le_pow_left (by decide : 2 ≤ 17) _
    _ = ∏ q ∈ S, 17^(v q) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ q ∈ S,q := Finset.prod_le_prod' small
    _ ≤ 2^a+1 := seed
    _ ≤ 2^(a+1) := by rw [pow_succ]; have := Nat.two_pow_pos a; omega
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp powers

private lemma pure_valuation_sum {e : ℕ} (P : Finset ℕ) (v : ℕ → ℕ)
    (inj : Set.InjOn v (P : Set ℕ)) (small : ∀ i ∈ P, 4*(v i)^2 ≤ e) :
    4*(∑ i ∈ P,v i) ≤ e := by
  classical
  by_cases ne : P.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨p,hp,hi⟩ := P.exists_max_image v ne
  let T := P.filter (fun i => 0 < v i)
  have eq : (∑ i ∈ P,v i) = ∑ i ∈ T,v i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with h <;> omega
  have cnt : T.card ≤ v p := by
    have map := Finset.card_le_card_of_injOn (s := T) (t := Finset.Icc 1 (v p)) v
      (fun i h => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp h).2,hi i (Finset.mem_filter.mp h).1⟩)
      (fun i h j k s => inj (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp k).1 s)
    simpa using map
  have lim : (∑ i ∈ T,v i) ≤ (v p)^2 := calc
    _ ≤ ∑ _i ∈ T, v p := Finset.sum_le_sum (fun i h => hi i (Finset.mem_filter.mp h).1)
    _ = T.card*v p := by simp
    _ ≤ (v p)^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ cnt
  rw [eq]
  exact (Nat.mul_le_mul_left 4 lim).trans (small p hp)

private lemma mixed_valuation_sum {e B L : ℕ} (M : Finset ℕ) (v : ℕ → ℕ)
    (count : M.card ≤ B) (small : ∀ i ∈ M, (v i)^2 ≤ L*e) :
    4*(∑ i ∈ M,v i) ≤ e+4*(B^2*L) := by
  classical
  by_cases ne : M.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨p,hp,hi⟩ := M.exists_max_image v ne
  have lim : (∑ i ∈ M,v i) ≤ B*v p := calc
    _ ≤ ∑ _i ∈ M, v p := Finset.sum_le_sum hi
    _ = M.card*v p := by simp
    _ ≤ B*v p := Nat.mul_le_mul_right _ count
  let C := B^2*L
  have square : (∑ i ∈ M,v i)^2 ≤ C*e := calc
    _ ≤ (B*v p)^2 := Nat.pow_le_pow_left lim 2
    _ = B^2*(v p)^2 := mul_pow B (v p) 2
    _ ≤ B^2*(L*e) := Nat.mul_le_mul_left _ (small p hp)
    _ = C*e := by dsimp [C]; ring
  have AM : 16*(C*e) ≤ (e+4*C)^2 := by
    zify
    nlinarith [sq_nonneg ((e:ℤ)-4*(C:ℤ))]
  have y : (4*(∑ i ∈ M,v i))^2 ≤ (e+4*C)^2 := calc
    _ = 16*(∑ i ∈ M,v i)^2 := by ring
    _ ≤ 16*(C*e) := Nat.mul_le_mul_left 16 square
    _ ≤ _ := AM
  exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp y

/-- A 17-adic balance split between the 2-term, bounded primes,
pure 17-power successors and mixed successors gives a linear exponent bound. -/
theorem seventeen_exponent_linear_of_balance {a e B L : ℕ} (P M : Finset ℕ) (v : ℕ → ℕ)
    (balance : e ≤ a+2+B^2+(∑ q ∈ P,v q)+(∑ q ∈ M,v q))
    (inj : Set.InjOn v (P : Set ℕ)) (pure : ∀ q ∈ P, 4*(v q)^2 ≤ e)
    (count : M.card ≤ B) (mixed : ∀ q ∈ M, (v q)^2 ≤ L*e) :
    e ≤ (4+2*B^2+2*(B^2*L))*(a+1) := by
  have p := pure_valuation_sum P v inj pure
  have m := mixed_valuation_sum M v count mixed
  have ebd : e ≤ 2*(a+2+B^2+B^2*L) := by omega
  apply ebd.trans
  nlinarith only [Nat.zero_le (a*(B^2+B^2*L)),Nat.zero_le a]

/-- The same exponent estimate with the linear and bounded terms separated. -/
theorem seventeen_exponent_additive_of_balance {a e B L : ℕ} (P M : Finset ℕ) (v : ℕ → ℕ)
    (balance : e ≤ a+2+B^2+(∑ q ∈ P,v q)+(∑ q ∈ M,v q))
    (inj : Set.InjOn v (P : Set ℕ)) (pure : ∀ q ∈ P, 4*(v q)^2 ≤ e)
    (count : M.card ≤ B) (mixed : ∀ q ∈ M, (v q)^2 ≤ L*e) :
    e ≤ 2*a+4+2*B^2+2*(B^2*L) := by
  have p := pure_valuation_sum P v inj pure
  have m := mixed_valuation_sum M v count mixed
  omega

/-- The tunable lower estimate and the additive upper bound put the exponent
of 2 within a quadratic function of the cap on the remaining primes. -/
theorem exponent_quadratic_of_outside_cap {a e B : ℕ}
    (lower : ∀ t : ℕ, a ≤ B^2+B+t+e/(t+1))
    (upper : e ≤ 4*a+4+2*B^2+2*B^2*(B^2+1)) :
    a ≤ 4*(B+1)^2+20 ∧ (2 ≤ B → a ≤ 4*(B+1)^2) := by
  let x := (B+1)^2
  let t := x+3
  let K := 4+2*B^2+2*B^2*(B^2+1)
  have ub : e ≤ 4*a+K := by dsimp [K]; omega
  have d := Nat.div_mul_le_self e (t+1)
  have h := Nat.mul_le_mul_right (t+1) (lower t)
  rw [Nat.add_mul] at h
  have main : a*x ≤ (B^2+B+t)*(t+1)+K := by
    have eq : a*(t+1) = a*x+4*a := by dsimp [t]; ring
    rw [eq] at h
    omega
  have cap (V : ℕ) (p : (B^2+B+t)*(t+1)+K ≤ V*x) : a ≤ V := by
    by_contra! v
    have bad := Nat.mul_lt_mul_of_pos_right v (show 0 < x by dsimp [x]; positivity)
    omega
  constructor
  · apply cap (4*x+20)
    dsimp [K,t,x]
    ring_nf
    omega
  · intro hb
    apply cap (4*x)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
    dsimp [K,t,x]
    ring_nf
    omega

/-- A divisor q of the 17-term whose successor has 17-adic factor 17^k
cannot recycle that factor freely: division of e by k produces a smaller
multiple of q, with a power of the complementary factor in its size bound. -/
theorem seventeen_root_successor_power {q s k e : ℕ} (sk : 0 < k) (ss : 0 < s)
    (shape : q+1=2*s*17^k) (seed : q ∣ 17^e+1) :
    17^k ≤ (2*s)^(e/k) := by
  let t := e/k
  let b := e%k
  have de : k*t+b=e := Nat.div_add_mod _ _
  have dr : 2*s*17^k ≡ 1 [MOD q] := by rw [← shape]; simp [Nat.ModEq]
  have red : (2*s)^t * 17^e ≡ 17^b [MOD q] := calc
    (2*s)^t * 17^e = (2*s*17^k)^t * 17^b := by
      rw [mul_pow (2*s) (17^k),← pow_mul, mul_assoc,← pow_add,de]
    _ ≡ 17^b [MOD q] := by simpa using (dr.pow t).mul_right (17^b)
  have hit : q ∣ 17^b+(2*s)^t := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply (red.add_right ((2*s)^t)).symm.trans
    rw [← Nat.mul_add_one]
    exact Nat.modEq_zero_iff_dvd.mpr (seed.mul_left _)
  have low := Nat.le_of_dvd (by positivity : 0 < 17^b+(2*s)^t) hit
  have upr := Nat.pow_lt_pow_right (by decide : 1<17) (Nat.mod_lt e sk)
  have two := Nat.mul_le_mul_right (17^k) (show 2 ≤ 2*s by omega)
  change 17^(e%k) < 17^k at upr
  change q ≤ 17^(e%k)+(2*s)^(e/k) at low
  omega

/-- In particular the distinct pure roots q=2*17^k−1 each use an exponent
k from the interval 4*k^2 ≤ e. -/
theorem pure_seventeen_root_square {q k e : ℕ} (shape : q+1=2*17^k)
    (seed : q ∣ 17^e+1) : 4*k^2 ≤ e := by
  by_cases nz : k=0
  · simp [nz]
  have bound := seventeen_root_successor_power (by omega : 0<k) (by decide : 0<1)
    (by simpa using shape) seed
  have pow : 2^(4*k) ≤ 2^(e/k) := calc
    2^(4*k) = 16^k := by rw [pow_mul]; rfl
    _ ≤ 17^k := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := by simpa using bound
  have ex := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp pow
  have le := (Nat.mul_le_mul_left k ex).trans (Nat.mul_div_le e k)
  nlinarith

/-- The same bound with any supplied upper binary-size surrogate L for the
complementary factor. -/
theorem seventeen_root_square_of_cap {q s k e L : ℕ} (ss : 0<s)
    (shape : q+1=2*s*17^k) (seed : q ∣ 17^e+1) (cap : 2*s≤17^L) :
    k^2 ≤ L*e := by
  by_cases nz : k=0
  · simp [nz]
  have bound := seventeen_root_successor_power (by omega : 0<k) ss shape seed
  have pow : 17^k ≤ 17^(L*(e/k)) := by
    rw [pow_mul]
    exact bound.trans (Nat.pow_le_pow_left cap _)
  have ex := (Nat.pow_le_pow_iff_right (by decide : 1<17)).mp pow
  have le := Nat.mul_le_mul_left L (Nat.mul_div_le e k)
  have mul := Nat.mul_le_mul_left k ex
  nlinarith only [le,mul]

/-- A cap on the primes outside both terms controls the 17-adic budget.
The hypotheses record only the distinct simple primes and the arithmetic
of their successors, so the bound is uniform in the exponent of 2. -/
theorem seventeen_bound_of_outside_cap {a e B : ℕ} (P : Finset ℕ) (v s : ℕ → ℕ)
    (balance : e ≤ a+1 + ∑ p ∈ P, v p) (prime : ∀ p ∈ P, p.Prime)
    (small : ∀ p ∈ P, p ≤ B → v p ≤ p)
    (seeds : ∀ p ∈ P, B < p → p ∣ 2^a+1 ∨ p ∣ 17^e+1)
    (high : ∀ p ∈ P, B < p → 0 < s p ∧ s p ≤ B.factorial ∧ p+1=2*s p*17^(v p))
    (mixed : (P.filter (fun p => B<p ∧ p+1 ≠ 2*17^(v p))).card ≤ B) :
    e ≤ 4*a+4+2*B^2+2*(B^2*(B^2+1)) := by
  classical
  let C := P.filter (fun p => p ≤ B)
  let H := P.filter (fun p => ¬ p ≤ B)
  let A := H.filter (fun p => p ∣ 2^a+1)
  let R := H.filter (fun p => ¬ p ∣ 2^a+1)
  let J := R.filter (fun p => p+1=2*17^(v p))
  let M := R.filter (fun p => ¬ p+1=2*17^(v p))
  have csplit : (∑ p ∈ C,v p)+(∑ p ∈ H,v p) = ∑ p ∈ P,v p :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have asplit : (∑ p ∈ A,v p)+(∑ p ∈ R,v p) = ∑ p ∈ H,v p :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have jsplit : (∑ p ∈ J,v p)+(∑ p ∈ M,v p) = ∑ p ∈ R,v p :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have subC : C ⊆ Finset.Icc 1 B := by
    intro p hp
    obtain ⟨mem,ub⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨(prime p mem).pos,ub⟩
  have Nc : C.card ≤ B := by
    have le := Finset.card_le_card subC
    rw [Nat.card_Icc] at le
    omega
  have sb : (∑ p ∈ C,v p) ≤ B^2 := calc
    _ ≤ ∑ _p ∈ C,B := Finset.sum_le_sum (fun p hp => by
      obtain ⟨mem,ub⟩ := Finset.mem_filter.mp hp
      exact (small p mem ub).trans ub)
    _ = C.card*B := by simp
    _ ≤ B^2 := by simpa only [pow_two] using Nat.mul_le_mul_right B Nc
  have ha (p : ℕ) (hp : p ∈ A) : p ∈ P ∧ B<p ∧ p ∣ 2^a+1 := by
    obtain ⟨hi,sd⟩ := Finset.mem_filter.mp hp
    obtain ⟨mem,gt⟩ := Finset.mem_filter.mp hi
    exact ⟨mem,by omega,sd⟩
  have subA : A ⊆ (2^a+1).primeFactors := by
    intro p hp
    obtain ⟨mem,_,sd⟩ := ha p hp
    exact Nat.mem_primeFactors.mpr ⟨prime p mem,sd,by positivity⟩
  have term := (Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q) subA).trans
    (Nat.prod_primeFactors_dvd (2^a+1))
  have big (p : ℕ) (hp : p ∈ A) : 17^(v p) ≤ p := by
    obtain ⟨mem,gt,_⟩ := ha p hp
    obtain ⟨pos,_,shape⟩ := high p mem gt
    have htwo := Nat.mul_le_mul_right (17^(v p)) (show 2 ≤ 2*s p by omega)
    have nonzero : 0 < 17^(v p) := by positivity
    omega
  have sa := two_seed_valuation_budget v big (Nat.le_of_dvd (by positivity) term)
  have hr (p : ℕ) (hp : p ∈ R) : p ∈ P ∧ B<p ∧ p ∣ 17^e+1 := by
    obtain ⟨hi,abs⟩ := Finset.mem_filter.mp hp
    obtain ⟨mem,gt⟩ := Finset.mem_filter.mp hi
    exact ⟨mem,by omega,(seeds p mem (by omega)).resolve_left abs⟩
  suffices e ≤ 2*(2*a)+4+2*B^2+2*(B^2*(B^2+1)) by omega
  apply seventeen_exponent_additive_of_balance (a := 2*a) J M v (by omega)
  · intro x hx y hy eq
    have a := (Finset.mem_filter.mp hx).2
    have b := (Finset.mem_filter.mp hy).2
    rw [eq] at a
    omega
  · intro p hp
    obtain ⟨mem,shape⟩ := Finset.mem_filter.mp hp
    exact pure_seventeen_root_square shape (hr p mem).2.2
  · apply (Finset.card_le_card (show M ⊆ P.filter (fun p => B<p ∧ p+1 ≠ 2*17^(v p)) by
      intro p hp
      obtain ⟨rm,ne⟩ := Finset.mem_filter.mp hp
      obtain ⟨pm,gt,_⟩ := hr p rm
      exact Finset.mem_filter.mpr ⟨pm,gt,ne⟩)).trans mixed
  · intro p hp
    obtain ⟨mem,gt,sd⟩ := hr p (Finset.mem_filter.mp hp).1
    obtain ⟨pos,cap,shape⟩ := high p mem gt
    apply seventeen_root_square_of_cap pos shape sd
    have power : B.factorial ≤ 17^(B^2) := calc
      B.factorial ≤ B^B := Nat.factorial_le_pow _
      _ ≤ (17^B)^B := Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1<17)).le _
      _ = _ := by rw [pow_two,pow_mul]
    rw [pow_succ]
    calc
      2*s p ≤ 17*17^(B^2) := Nat.mul_le_mul (by decide) (cap.trans power)
      _ = _ := Nat.mul_comm _ _

theorem successor_exponent_count {P : Finset ℕ} {a e B : ℕ}
    (hp : ∀ p ∈ P, 1 < p) (h2 : a = ∑ p ∈ P, (p+1).factorization 2)
    (h17 : ∑ p ∈ P, (p+1).factorization 17 ≤ e)
    (unit : ∀ p ∈ P, B < p → (p+1).factorization 2=1)
    (mixed : ((P.filter (fun p => B < p)).filter (fun p => p+1 ≠ 2*17^((p+1).factorization 17))).card ≤ B)
    (t : ℕ) : a ≤ B^2 + B + t + e/(t+1) := by
  classical
  let d := fun p : ℕ => (p+1).factorization 2
  let k := fun p : ℕ => (p+1).factorization 17
  let X := P.filter (fun p => B < p)
  let S := P.filter (fun p => ¬ B < p)
  let Pure := fun p : ℕ => p+1 = 2*17^(k p)
  let Y := X.filter Pure
  let L := Y.filter (fun p => k p ≤ t)
  let H := Y.filter (fun p => ¬ k p ≤ t)
  have mass : a = X.card + ∑ p ∈ S, d p := by
    have hx : ∑ p ∈ X, d p = X.card := calc
      _ = ∑ _p ∈ X, 1 := Finset.sum_congr rfl (fun p h =>
        unit p (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2)
      _ = _ := by simp
    rw [h2,← hx]
    exact (Finset.sum_filter_add_sum_filter_not P (fun p => B < p) d).symm
  have smem : S ⊆ Finset.Icc 1 B := by
    intro p h
    obtain ⟨hm,le⟩ := Finset.mem_filter.mp h
    exact Finset.mem_Icc.mpr ⟨by have := hp p hm; omega,by omega⟩
  have sc : S.card ≤ B := by simpa using Finset.card_le_card smem
  have small : ∑ p ∈ S, d p ≤ B^2 := calc
    _ ≤ ∑ _p ∈ S, B := by
      apply Finset.sum_le_sum
      intro p h
      have pb := (Finset.mem_Icc.mp (smem h)).2
      apply Nat.factorization_le_of_le_pow
      exact (show p+1 ≤ B+1 by omega).trans (show B+1 ≤ 2^B from Nat.lt_two_pow_self)
    _ = S.card*B := by simp
    _ ≤ B^2 := by simpa [pow_two] using Nat.mul_le_mul_right B sc
  have partition : Y.card+(X.filter (fun p => ¬ Pure p)).card = X.card :=
    Finset.card_filter_add_card_filter_not Pure
  have pSize : X.card ≤ Y.card + B := by
    change (X.filter (fun p => ¬ Pure p)).card ≤ B at mixed
    omega
  have pieces : L.card+H.card=Y.card := Finset.card_filter_add_card_filter_not (fun p => k p ≤ t)
  have low : L.card ≤ t := by
    have bound := Finset.card_le_card_of_injOn (s:=L) (t:=Finset.Icc 1 t) k (by
      intro p h
      obtain ⟨hy,le⟩ := Finset.mem_filter.mp h
      obtain ⟨hx,ep⟩ := Finset.mem_filter.mp hy
      have := hp p (Finset.mem_filter.mp hx).1
      have nz : k p ≠ 0 := by
        intro z
        change p+1 = 2*17^(k p) at ep
        rw [z] at ep
        simp at ep
        omega
      exact Finset.mem_Icc.mpr ⟨by omega,le⟩) (by
      intro p ph q qh eq
      have pe := (Finset.mem_filter.mp (Finset.mem_filter.mp ph).1).2
      have qe := (Finset.mem_filter.mp (Finset.mem_filter.mp qh).1).2
      change p+1=2*17^(k p) at pe
      change q+1=2*17^(k q) at qe
      rw [eq] at pe
      omega)
    simpa using bound
  have high : H.card ≤ e/(t+1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<t+1)).mpr
    calc H.card*(t+1) = ∑ _p ∈ H, (t+1) := by simp
         _ ≤ ∑ p ∈ H, k p := Finset.sum_le_sum (fun p h => by
           have := (Finset.mem_filter.mp h).2
           omega)
         _ ≤ ∑ p ∈ P, k p := Finset.sum_le_sum_of_subset (fun p h =>
           (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1)
         _ ≤ e := h17
  omega

/-- Every large mixed successor uses its own ordinary prime outside the two seed terms. -/
private lemma mixed_roots_card {n B : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (cap : ∀ p ∈ n.primeFactors, ¬ p ∣ 2^(padicValNat 2 n)+1 →
      ¬ p ∣ 17^(n.factorization 17)+1 → p ≤ B)
    (shape : ∀ p ∈ ordinaryPrimes n, B<p →
      let d := (p+1)/2
      let u := ordCompl[17] d
      0<u ∧ u≤B.factorial ∧ p+1=2*u*17^((p+1).factorization 17) ∧
      u ∣ d ∧ ¬2∣u ∧ ¬17∣u) :
    ((ordinaryPrimes n).filter (fun p => B<p ∧ p+1≠2*17^((p+1).factorization 17))).card ≤ B := by
  classical
  let X := (ordinaryPrimes n).filter (fun p => B<p ∧ p+1≠2*17^((p+1).factorization 17))
  have assign (p : ℕ) (hx : p ∈ X) : ∃ s : ℕ, s ∈ Finset.Icc 1 B ∧ s ∣ p+1 ∧
      ∀ q ∈ X, s ∣ q+1 → p=q := by
    obtain ⟨hm,pb,mixed⟩ := Finset.mem_filter.mp hx
    obtain ⟨pp,p2,p17,pn⟩ := ordinary_mem hm
    let u := ordCompl[17] ((p+1)/2)
    obtain ⟨up,_,eq,ud,no2,no17⟩ := shape p hm pb
    change p+1=2*u*17^((p+1).factorization 17) at eq
    have ne : u ≠ 1 := by intro z; apply mixed; simpa [z] using eq
    have sp := Nat.minFac_prime ne
    have sd := Nat.minFac_dvd u
    have s2 : u.minFac ≠ 2 := fun eq => no2 ((congrArg (fun t : ℕ => t ∣ u) eq).mp sd)
    have s17 : u.minFac ≠ 17 := fun eq => no17 ((congrArg (fun t : ℕ => t ∣ u) eq).mp sd)
    have odd := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
    have edge : u.minFac ∣ p+1 := (sd.trans ud).trans (Nat.div_dvd_of_dvd (by omega : 2 ∣ p+1))
    obtain ⟨sn,not2,not17,only⟩ := successor_sources h rep sp s2 s17 pp p2 p17 pn edge
    refine ⟨u.minFac,Finset.mem_Icc.mpr ⟨sp.pos,cap _ (Nat.mem_primeFactors.mpr ⟨sp,sn,h.2.ne'⟩) not2 not17⟩,
      edge,?_⟩
    intro q hq sq
    obtain ⟨qp,q2,q17,qn⟩ := ordinary_mem (Finset.mem_filter.mp hq).1
    exact only q qp q2 q17 qn sq
  choose! S spec using assign
  have bound := Finset.card_le_card_of_injOn (s:=X) (t:=Finset.Icc 1 B) S
    (fun p h => (spec p h).1) (fun p hp q hq eq => (spec p hp).2.2 q hq (eq ▸ (spec q hq).2.1))
  simpa using bound

/-- If 17 is the only repeated odd prime and both exponents are even, the
largest prime outside the two divisor-sum terms bounds the exponent of 2
quadratically. This estimate also applies to composite odd parts. -/
theorem exponent_bounds_outside_two_terms {n B : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (av : Even (padicValNat 2 n)) (ev : Even (n.factorization 17)) (b2 : 2 ≤ B)
    (cap : ∀ p ∈ n.primeFactors, ¬p ∣ 2^(padicValNat 2 n)+1 →
      ¬p ∣ 17^(n.factorization 17)+1 → p ≤ B) :
    padicValNat 2 n ≤ 4*(B+1)^2 ∧
      n.factorization 17 ≤ 16*(B+1)^2+4+2*B^2+2*(B^2*(B^2+1)) := by
  let a := padicValNat 2 n
  let e := n.factorization 17
  let P := ordinaryPrimes n
  let v := fun p : ℕ => (p+1).factorization 17
  let s := fun p : ℕ => ordCompl[17] ((p+1)/2)
  have dv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h
  have ap := (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mp dv
  rw [Nat.factorization_def n Nat.prime_two] at ap
  have pr : Nat.Prime 17 := by decide
  have es := (pr.pow_dvd_iff_le_factorization h.2.ne').mp ((rep 17).mpr rfl).2.2
  have ep : 0<e := by dsimp [e]; omega
  obtain ⟨two,lo,hi⟩ := kernel_exponent_sums h rep (a:=a) (e:=e) rfl rfl ap ep
  have shape (p : ℕ) (hp : p ∈ P) (big : B<p) := large_ordinary_shape h rep rfl rfl av ev cap hp big
  have mixed := mixed_roots_card h rep cap (fun p hp big => (shape p hp big).2)
  have seeds (p : ℕ) (hp : p ∈ P) (big : B<p) : p ∣ 2^a+1 ∨ p ∣ 17^e+1 := by
    by_contra! neg
    obtain ⟨pp,_,_,pn⟩ := ordinary_mem hp
    exact big.not_ge (cap p (Nat.mem_primeFactors.mpr ⟨pp,pn,h.2.ne'⟩) neg.1 neg.2)
  have upper := seventeen_bound_of_outside_cap P v s hi (fun p hp => (ordinary_mem hp).1)
    (fun p _ _ => Nat.lt_succ_iff.mp (Nat.factorization_lt 17 (Nat.succ_ne_zero p)))
    seeds (fun p hp big => ⟨(shape p hp big).2.1,(shape p hp big).2.2.1,(shape p hp big).2.2.2.1⟩) mixed
  have lower := successor_exponent_count (a:=a) (e:=e) (B:=B) (fun p (hp : p ∈ P) => (ordinary_mem hp).1.one_lt)
    two lo (fun p hp big => (shape p hp big).1) (by simpa only [Finset.filter_filter] using mixed)
  have bound := (exponent_quadratic_of_outside_cap lower (by simpa only [Nat.mul_assoc] using upper)).2 b2
  exact ⟨bound,by change e ≤ _; omega⟩

/-- The largest prime outside the two divisor-sum terms is supplied
directly by a prime occurring in one of the two terms. -/
theorem outside_cap_of_seed_successors {n B : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17) (b17 : 17 ≤ B)
    (cap : ∀ q ∈ ordinaryPrimes n,
      q ∣ 2^(padicValNat 2 n)+1 ∨ q ∣ 17^(n.factorization 17)+1 →
      ∀ s : ℕ, s.Prime → s ≠ 2 → s ≠ 17 → s ∣ q+1 → s ≤ B) :
    ∀ s ∈ n.primeFactors, ¬ s ∣ 2^(padicValNat 2 n)+1 →
      ¬ s ∣ 17^(n.factorization 17)+1 → s ≤ B := by
  classical
  let a := padicValNat 2 n
  let e := n.factorization 17
  let P := ordinaryPrimes n
  have pe : 2 ∣ 17^e+1 := by
    have o := Nat.odd_iff.mp ((by decide : Odd 17).pow (n:=e))
    omega
  have pr : Nat.Prime 17 := by decide
  obtain ⟨zn,simple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' rep
  obtain ⟨_,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨pr,zn,h.2.ne'⟩) (by decide) simple
  have F : ((n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({17} : Finset ℕ))) = P := by
    ext p
    simp [P,ordinaryPrimes,and_comm,and_left_comm]
  rw [F,Nat.factorization_def n Nat.prime_two] at E
  let X := P.filter (fun p => ¬ p ∣ 2^a+1 ∧ ¬ p ∣ 17^e+1)
  have supplier (s : ℕ) (xs : s ∈ X) : ∃ q ∈ P, s ∣ q+1 ∧ s<q := by
    obtain ⟨sm,xa,xe⟩ := Finset.mem_filter.mp xs
    obtain ⟨sp,s2,_,_⟩ := ordinary_mem sm
    have spr : s ∣ ∏ p ∈ P, p := Finset.dvd_prod_of_mem id sm
    have d := spr.mul_left (2^(a+1)*17^e)
    change s ∣ 2^(padicValNat 2 n+1)*17^(n.factorization 17)*(∏ p ∈ P, p) at d
    rw [← E] at d
    have seed : ¬ s ∣ (2^a+1)*(1+17^e) := by
      intro bad
      rcases sp.dvd_mul.mp bad with x | x
      · exact xa x
      · exact xe (by simpa [Nat.add_comm] using x)
    have prod := (sp.dvd_mul.mp d).resolve_left seed
    obtain ⟨q,qm,dq⟩ := (Prime.dvd_finsetProd_iff sp.prime _).mp prod
    obtain ⟨qp,q2,_,_⟩ := ordinary_mem qm
    have ls := Nat.le_of_dvd (by omega : 0 < q+1) dq
    have so := Nat.odd_iff.mp (sp.odd_of_ne_two s2)
    have qo := Nat.odd_iff.mp (qp.odd_of_ne_two q2)
    have n : s ≠ q := by
      intro eq
      subst s
      exact qp.not_dvd_one ((Nat.dvd_add_right (dvd_refl q)).mp dq)
    exact ⟨q,qm,dq,by omega⟩
  intro s sn xa xe
  have s2 : s ≠ 2 := fun z => xe ((congrArg (fun i : ℕ => i ∣ 17^e+1) z).mpr pe)
  by_cases s17 : s = 17
  · simpa [s17] using b17
  have xs : s ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨s17,Finset.mem_erase.mpr ⟨s2,sn⟩⟩,xa,xe⟩
  let z := X.max' ⟨s,xs⟩
  have zm : z ∈ X := Finset.max'_mem _ _
  obtain ⟨q,qm,dz,lt⟩ := supplier z zm
  have rt : q ∣ 2^a+1 ∨ q ∣ 17^e+1 := by
    by_contra! no
    have qx : q ∈ X := Finset.mem_filter.mpr ⟨qm,no⟩
    exact (not_lt_of_ge (Finset.le_max' X q qx)) lt
  obtain ⟨zp,z2,z17,_⟩ := ordinary_mem (Finset.mem_filter.mp zm).1
  exact (Finset.le_max' X s xs).trans (cap q qm rt z zp z2 z17 dz)

/-- Bounding the primes outside both terms and the two exponents bounds
the entire candidate. Each other prime appears only to its first power. -/
theorem bounded_n_of_outside_cap {n A E B : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (aBound : padicValNat 2 n ≤ A) (eBound : n.factorization 17 ≤ E)
    (cap : ∀ p ∈ n.primeFactors, ¬ p ∣ 2^(padicValNat 2 n)+1 →
      ¬ p ∣ 17^(n.factorization 17)+1 → p ≤ B) :
    n ≤ 2^A*17^E*(2^A+1)*(17^E+1)*B.factorial := by
  let x := 2^(padicValNat 2 n)
  let y := 17^(n.factorization 17)
  let L : List ℕ := [x,y,x+1,y+1,B.factorial]
  have piece {z : ℕ} (mem : z ∈ L) : z ∣ L.prod := List.dvd_prod mem
  have main : n ∣ L.prod := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k pp pk
    by_cases p2 : p=2
    · subst p
      have vk := (Nat.prime_two.pow_dvd_iff_le_factorization h.2.ne').mp pk
      rw [Nat.factorization_def n Nat.prime_two] at vk
      exact (Nat.pow_dvd_pow 2 vk).trans (piece (show x ∈ L by simp [L]))
    by_cases p17 : p=17
    · subst p
      have vk := (pp.pow_dvd_iff_le_factorization h.2.ne').mp pk
      exact (Nat.pow_dvd_pow 17 vk).trans (piece (show y ∈ L by simp [L]))
    have low : k ≤ 1 := by
      by_contra! high
      exact p17 ((rep p).mp ⟨pp,p2,(Nat.pow_dvd_pow p high).trans pk⟩)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp low with rfl | rfl
    · simp
    rw [pow_one] at pk ⊢
    by_cases dx : p ∣ x+1
    · exact dx.trans (piece (show x+1 ∈ L by simp [L]))
    by_cases dy : p ∣ y+1
    · exact dy.trans (piece (show y+1 ∈ L by simp [L]))
    exact (Nat.dvd_factorial pp.pos (cap p (Nat.mem_primeFactors.mpr ⟨pp,pk,h.2.ne'⟩) dx dy)).trans
      (piece (show B.factorial ∈ L by simp [L]))
  have prod : L.prod = x*y*(x+1)*(y+1)*B.factorial := by simp [L,Nat.mul_assoc]
  rw [prod] at main
  have xp : 0<x := by dsimp [x]; positivity
  have yp : 0<y := by dsimp [y]; positivity
  have bx : x ≤ 2^A := Nat.pow_le_pow_right (by decide) aBound
  have by' : y ≤ 17^E := Nat.pow_le_pow_right (by decide) eBound
  apply (Nat.le_of_dvd (by positivity) main).trans
  gcongr

/-- Within the whole even-exponent repeated-17 family, finiteness is
equivalent to a uniform bound on the ordinary prime divisors of q+1
for primes q in either divisor-sum term. -/
theorem finite_even_repeated_seventeen_iff :
    let family : Set ℕ := {n | Erdos1052.IsUnitaryPerfect n ∧
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17) ∧
      Even (padicValNat 2 n) ∧ Even (n.factorization 17)}
    family.Finite ↔ ∃ B : ℕ, ∀ n ∈ family, ∀ q ∈ (n.primeFactors.erase 2).erase 17,
      (q ∣ 2^(padicValNat 2 n)+1 ∨ q ∣ 17^(n.factorization 17)+1) →
      ∀ s : ℕ, s.Prime → s ≠ 2 → s ≠ 17 → s ∣ q+1 → s ≤ B := by
  dsimp only
  constructor
  · intro finite
    obtain ⟨M,bounded⟩ := finite.bddAbove
    refine ⟨M+1,?_⟩
    intro n hn q hq _ s _ _ _ sq
    have h := hn.1
    have qn := (ordinary_mem (n:=n) hq).2.2.2
    have qle := Nat.le_of_dvd h.2 qn
    exact (Nat.le_of_dvd (Nat.succ_pos q) sq).trans (Nat.succ_le_succ (qle.trans (bounded hn)))
  · rintro ⟨C,cap⟩
    let B := max 17 C
    let A := 4*(B+1)^2
    let E := 16*(B+1)^2+4+2*B^2+2*(B^2*(B^2+1))
    apply (Set.finite_Iic (2^A*17^E*(2^A+1)*(17^E+1)*B.factorial)).subset
    intro n hn
    obtain ⟨h,rep,av,ev⟩ := hn
    have outside := outside_cap_of_seed_successors h rep (B:=B) (le_max_left _ _)
      (fun q hq root s sp s2 s17 edge =>
        (cap n ⟨h,rep,av,ev⟩ q hq root s sp s2 s17 edge).trans (le_max_right _ _))
    have b2 : 2 ≤ B := (by decide : 2 ≤ 17).trans (le_max_left _ _)
    obtain ⟨ba,be⟩ := exponent_bounds_outside_two_terms h rep av ev b2 outside
    exact bounded_n_of_outside_cap h rep ba be outside

/-- A uniform cap on one suitable witness for each prime power gives an
explicit upper bound on the exponent. Only these selected primes are capped. -/
theorem exponent_bound_of_bounded_witnesses {a m B : ℕ} (eq : a = 4*m)
    (bound : ∀ r j : ℕ, r.Prime → r^(j+1) ∣ m →
      ∃ q : ℕ, 1 < q ∧ q ≤ B ∧ 24*r^(j+1) ∣ q-1) :
    a ∣ 4*(Finset.Icc 1 ((B-1)/24)).lcm id ∧
    a ≤ 4*(Finset.Icc 1 ((B-1)/24)).lcm id := by
  let S := Finset.Icc 1 ((B-1)/24)
  have L : 0 < S.lcm id := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun x hx =>
    (show 0 < x from (Finset.mem_Icc.mp hx).1).ne'))
  have d : m ∣ S.lcm id := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro r k rp div
    cases k with
    | zero => simp
    | succ j =>
      obtain ⟨q,lo,hi,sp⟩ := bound r j rp div
      have lim := Nat.le_of_dvd (show 0 < q-1 by omega) sp
      have pos := rp.pos
      have mem : r^(j+1) ∈ S := Finset.mem_Icc.mpr ⟨show 0 < r^(j+1) by positivity,by omega⟩
      exact Finset.dvd_lcm (f := id) mem
  have full : a ∣ 4*S.lcm id := eq ▸ Nat.mul_dvd_mul_left 4 d
  exact ⟨full,Nat.le_of_dvd (by positivity) full⟩

/-- The ordinary prime divisors of n outside the divisor sums of 2 and 17. -/
private def outsidePrimes (n : ℕ) : Finset ℕ :=
  (ordinaryPrimes n).filter (fun s => ¬s ∣ 2^(padicValNat 2 n)+1 ∧ ¬s ∣ 17^(n.factorization 17)+1)

private lemma ordinary_of_dvd {n p : ℕ} (hn : n ≠ 0) (pp : p.Prime) (p2 : p ≠ 2)
    (p17 : p ≠ 17) (pn : p ∣ n) : p ∈ ordinaryPrimes n :=
  Finset.mem_erase.mpr ⟨p17,Finset.mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pp,pn,hn⟩⟩⟩

private lemma outside_child {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17)
    (hq : q ∈ ordinaryPrimes n) (q4 : q%4=1)
    (mix : q+1 ≠ 2*17^((q+1).factorization 17)) :
    ∃ s ∈ outsidePrimes n, s ∣ q+1 := by
  obtain ⟨qp,q2,q17,qn⟩ := ordinary_mem hq
  let d := (q+1)/2
  let u := ordCompl[17] d
  have twice : q+1=2*d := by dsimp [d]; omega
  have nz : d ≠ 0 := by have := qp.two_le; omega
  have val : (q+1).factorization 17=d.factorization 17 := by
    rw [twice,Nat.factorization_mul (by decide : 2 ≠ 0) nz,Finsupp.add_apply]
    norm_num [Nat.prime_two.factorization,Finsupp.single_apply]
  have eu := Nat.ordProj_mul_ordCompl_eq_self d 17
  change 17^d.factorization 17*u=d at eu
  have une : u≠1 := by
    intro one
    rw [one,mul_one] at eu
    exact mix (by rw [val,eu]; exact twice)
  let s := u.minFac
  have sp := Nat.minFac_prime une
  have sd := (Nat.minFac_dvd u).trans (Nat.ordCompl_dvd d 17)
  have edge := sd.trans (show d ∣ q+1 from twice ▸ dvd_mul_left d 2)
  have s2 : s ≠ 2 := by intro equ; change s ∣ d at sd; rw [equ] at sd; omega
  have s17 : s ≠ 17 := by
    intro equ
    have dv : s ∣ u := Nat.minFac_dvd u
    rw [equ] at dv
    exact (Nat.not_dvd_ordCompl (by decide : Nat.Prime 17) nz) dv
  obtain ⟨sn,ban2,ban17,_⟩ := successor_sources h rep sp s2 s17 qp q2 q17 qn edge
  exact ⟨s,Finset.mem_filter.mpr ⟨ordinary_of_dvd h.2.ne' sp s2 s17 sn,ban2,ban17⟩,edge⟩

private lemma source_unique {n s q p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ t, t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n ↔ t=17)
    (hs : s ∈ outsidePrimes n) (hq : q ∈ ordinaryPrimes n) (hp : p ∈ ordinaryPrimes n)
    (sq : s ∣ q+1) (sp : s ∣ p+1) : q=p := by
  obtain ⟨prime,s2,s17,_⟩ := ordinary_mem (Finset.mem_filter.mp hs).1
  obtain ⟨qp,q2,q17,qn⟩ := ordinary_mem hq
  obtain ⟨pp,p2,p17,pn⟩ := ordinary_mem hp
  exact (successor_sources h rep prime s2 s17 qp q2 q17 qn sq).2.2.2 p pp p2 p17 pn sp

private lemma count_supplied_orders {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ t, t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n ↔ t=17)
    (S : Finset ℕ) (f : ℕ → ℕ)
    (sup : ∀ x ∈ S, ∃ q ∈ ordinaryPrimes n, ∃ s ∈ outsidePrimes n, s ∣ q+1 ∧ f q=x) :
    S.card ≤ (outsidePrimes n).card := by
  classical
  choose! Q hQ W hW edge ord using sup
  apply Finset.card_le_card_of_injOn (s:=S) (t:=outsidePrimes n) W hW
  intro x hx y hy eq
  have same := source_unique h rep (hW x hx) (hQ x hx) (hQ y hy) (edge x hx) (eq ▸ edge y hy)
  exact (ord x hx).symm.trans (same ▸ ord y hy)


private lemma pure_root_square_valuation {p k : ℕ} (p1 : 1<p) (eq : p+1=2*17^k) :
    padicValNat 17 (p^2-1)=k := by
  have hp : Fact (Nat.Prime 17) := ⟨by decide⟩
  have kp : k ≠ 0 := by intro z; rw [z] at eq; simp at eq; omega
  have dv := (dvd_pow_self 17 kp).trans ((dvd_mul_left (17^k) 2) : 17^k ∣ 2*17^k)
  rw [← eq] at dv
  have n : ¬17 ∣ p-1 := by omega
  have ss : p^2-1=(p+1)*(p-1) := by simpa using Nat.pow_two_sub_pow_two p 1
  rw [ss,padicValNat.mul (by omega) (by omega),padicValNat.eq_zero_of_not_dvd n,eq,
    padicValNat.mul (by decide : 2 ≠ 0) (by positivity),padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by decide : ¬17 ∣ 2)]
  omega

private lemma seventeen_component_val {d r U : ℕ} (dp : 0<d) (rb : 1<r)
    (eq : 17^(d*r)+1=(17^d+1)*U) : 1<U ∧ padicValNat 17 (U^2-1)=d := by
  have hp : Fact (Nat.Prime 17) := ⟨by decide⟩
  let x := 17^d
  have xl : 1<x := Nat.one_lt_pow dp.ne' (by decide)
  have xd : 17 ∣ x := dvd_pow_self 17 dp.ne'
  have r1 : r-1 ≠ 0 := by omega
  have yp : 1<x^(r-1) := Nat.one_lt_pow r1 xl
  have xr : x^r=x*x^(r-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (show 1 ≤ r by omega)]
  rw [pow_mul] at eq
  change x^r+1=(x+1)*U at eq
  have lr := Nat.pow_lt_pow_right xl rb
  simp only [pow_one] at lr
  have ub : 1<U := by
    by_contra! small
    have h := Nat.mul_le_mul_left (x+1) small
    omega
  have eu : (x+1)*(U-1)=x*(x^(r-1)-1) := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib,Nat.mul_one,Nat.mul_one,← xr,← eq]
    omega
  have ev := congrArg (padicValNat 17) eu
  rw [padicValNat.mul (by omega) (by omega),padicValNat.mul (by omega) (by omega)] at ev
  have xz := padicValNat.eq_zero_of_not_dvd (by omega : ¬ 17 ∣ x+1)
  have yd := xd.trans (dvd_pow_self x r1)
  have yz := padicValNat.eq_zero_of_not_dvd (by omega : ¬17 ∣ x^(r-1)-1)
  have xv : padicValNat 17 x=d := padicValNat.prime_pow d
  have v : padicValNat 17 (U-1)=d := by omega
  have ud : 17 ∣ U-1 := by
    apply (Nat.pow_dvd_iff_le_padicValNat (k:=1) (by decide : 17 ≠ 1) (by omega : U-1 ≠ 0)).mpr
    omega
  have ss : U^2-1=(U+1)*(U-1) := by simpa using Nat.pow_two_sub_pow_two U 1
  refine ⟨ub,?_⟩
  rw [ss,padicValNat.mul (by omega) (by omega),v,padicValNat.eq_zero_of_not_dvd (by omega : ¬17 ∣ U+1),Nat.zero_add]


/-- An all-pure squarefree component contains the prime given by its first
nontrivial 17-adic digit after squaring. -/
theorem pure_component_pivot_general {d U : ℕ} (ub : 1<U) (uv : padicValNat 17 (U^2-1)=d)
    (sq : Squarefree U) (pure : ∀ q ∈ U.primeFactors, q+1=2*17^((q+1).factorization 17)) :
    2*17^d-1 ∈ U.primeFactors := by
  classical
  let S := U.primeFactors
  let k := fun q : ℕ => (q+1).factorization 17
  have ne : S.Nonempty := ⟨U.minFac,Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd U,by omega⟩⟩
  obtain ⟨p,pm,minp⟩ := S.exists_min_image k ne
  have val (q : ℕ) (hq : q∈S) : padicValNat 17 (q^2-1)=k q :=
    pure_root_square_valuation (Nat.prime_of_mem_primeFactors hq).one_lt (pure q hq)
  have test (z j : ℕ) (zp : 1<z) : z^2 ≡ 1 [MOD 17^j] ↔ j ≤ padicValNat 17 (z^2-1) := by
    have z2 : 1<z^2 := Nat.one_lt_pow (by decide) zp
    have e := (Nat.modEq_iff_dvd' (n:=17^j) z2.le).trans (Nat.pow_dvd_iff_le_padicValNat (by decide : 17 ≠ 1) (by omega))
    exact ⟨fun h => e.mp h.symm,fun h => (e.mpr h).symm⟩
  have mult : (∏ q ∈ S, q^2)=U^2 := by
    rw [Finset.prod_pow,Nat.prod_primeFactors_of_squarefree sq]
  have allbase : U^2 ≡ 1 [MOD 17^(k p)] := by
    rw [← mult]
    apply Nat.ModEq.prod_one
    intro q hq
    apply (test q _ (Nat.prime_of_mem_primeFactors hq).one_lt).mpr
    rw [val q hq]
    exact minp q hq
  have pair : U^2 ≡ p^2 [MOD 17^(k p+1)] := by
    rw [← mult]
    apply Nat.prod_modEq_single (a:=p) (fun h => (h pm).elim)
    intro q hq nq
    have strict : k p < k q := by
      have le := minp q hq
      have ne : k q ≠ k p := by
        intro same
        have h1 := pure p pm
        have h2 := pure q hq
        change q+1=2*17^(k q) at h2
        change p+1=2*17^(k p) at h1
        rw [same] at h2
        exact nq (by omega)
      omega
    apply (test q _ (Nat.prime_of_mem_primeFactors hq).one_lt).mpr
    rw [val q hq]
    omega
  have bound := (test U _ ub).mp allbase
  have high : d ≤ k p := by
    by_contra! big
    have u1 := (test U (k p+1) ub).mpr (by omega)
    have p1 := (test p _ (Nat.prime_of_mem_primeFactors pm).one_lt).mp (pair.symm.trans u1)
    rw [val p pm] at p1
    omega
  have eqk : k p=d := by omega
  have e := pure p pm
  change p+1=2*17^(k p) at e
  rw [eqk] at e
  exact (show 2*17^d-1=p by omega) ▸ pm

/-- If every prime of an odd 17-component has successor twice a power of
17, the component contains the specific prime 2*17^d-1. -/
theorem pure_component_pivot {d r U : ℕ} (dp : 0<d) (rb : 1<r)
    (eq : 17^(d*r)+1=(17^d+1)*U) (sq : Squarefree U)
    (pure : ∀ q ∈ U.primeFactors, q+1=2*17^((q+1).factorization 17)) :
    2*17^d-1 ∈ U.primeFactors := by
  obtain ⟨ub,uv⟩ := seventeen_component_val dp rb eq
  exact pure_component_pivot_general ub uv sq pure

/-- Every component beyond the first power of its odd prime forces a root
whose successor contains an odd prime other than 17. -/
theorem mixed_component_of_square {d r U : ℕ} (dp : 0<d) (rb : 1<r)
    (eq : 17^(d*r)+1=(17^d+1)*U) (sq : Squarefree U) (rd : r≤d) :
    ∃ q ∈ U.primeFactors, q+1≠2*17^((q+1).factorization 17) := by
  by_contra! pure
  have mem := pure_component_pivot dp rb eq sq pure
  let q := 2*17^d-1
  have eqp : q+1=2*17^d := by
    dsimp [q]
    have : 0 < 17^d := by positivity
    omega
  have sd : q ∣ 17^(d*r)+1 := (Nat.dvd_of_mem_primeFactors mem).trans (eq ▸ dvd_mul_left _ _)
  have bad := pure_seventeen_root_square eqp sd
  have b := Nat.mul_le_mul_left d rd
  nlinarith [show 0<d^2 by positivity]

/-- Prime divisors of the successive odd prime-power components of the
17 seed have distinct multiplicative orders at the common base -17^(2^t). -/
theorem seventeen_component_profile {n t w r j : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17)
    (ee : n.factorization 17=2^t*w) (wo : Odd w) (rp : r.Prime) (div : r^(j+1) ∣ w) :
    let d := 2^t*r^j
    ∃ U : ℕ, 17^(d*r)+1=(17^d+1)*U ∧ Squarefree U ∧
      ∀ q ∈ U.primeFactors, q.Prime ∧ q≠2 ∧ q≠17 ∧ q∣n ∧
      q∣17^(n.factorization 17)+1 ∧ orderOf (-(17^(2^t) : ZMod q))=r^(j+1) := by
  classical
  let d := 2^t*r^j
  let b := 17^(2^t)
  let M := r^(j+1)
  have db : b^(r^j)=17^d := by dsimp [b,d]; rw [pow_mul]
  have mb : b^M=17^(d*r) := by dsimp [b,d,M]; rw [← pow_mul,pow_succ r j,Nat.mul_assoc]
  have mo := (Nat.odd_mul.mp (div.choose_spec ▸ wo)).1
  have do' := (Nat.odd_mul.mp (div.choose_spec ▸ wo)).2
  have r2 : r≠2 := by
    intro es
    subst r
    have z := dvd_pow_self 2 (by omega : j+1 ≠ 0)
    have f := z.trans div
    have o := Nat.odd_iff.mp wo
    omega
  have ro := rp.odd_of_ne_two r2
  have drpos : 0<d*r := by dsimp [d]; have := rp.pos; positivity
  have seedpos : 0 < n.factorization 17 := by rw [ee]; exact Nat.mul_pos (by positivity) wo.pos
  have no17 : ¬17 ∣ 17^(n.factorization 17)+1 := by
    have dvd := dvd_pow_self 17 seedpos.ne'
    omega
  have pr : Nat.Prime 17 := by decide
  obtain ⟨zn,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' rep
  have term := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p)
    (Nat.mem_primeFactors.mpr ⟨pr,zn,h.2.ne'⟩)
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h,Nat.add_comm 1 _] at term
  have sqSeed : Squarefree (17^n.factorization 17+1) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q qp twice
    have dv := (dvd_mul_right q q).trans twice
    have no : q ≠ 2 := by
      intro e
      rw [e] at twice
      have pow := (show 17 ≡ 1 [MOD 4] by decide).pow (n.factorization 17)
      simp only [one_pow] at pow
      change 17^n.factorization 17%4=1 at pow
      omega
    have qs : Odd (q*q) := Nat.odd_mul.mpr ⟨qp.odd_of_ne_two no,qp.odd_of_ne_two no⟩
    have qn := qs.coprime_two_right.dvd_of_dvd_mul_left (twice.trans term)
    have z := (rep q).mp ⟨qp,no,by simpa [pow_two] using qn⟩
    exact no17 (z ▸ dv)
  have big : b^M+1 ∣ 17^n.factorization 17+1 := by
    rw [ee,div.choose_spec,pow_mul 17,Nat.pow_mul]
    simpa [b,M] using do'.nat_add_dvd_pow_add_pow (b^M) 1
  have den : b^(r^j)+1 ∣ b^M+1 := by
    dsimp [M]
    rw [pow_succ r j,pow_mul]
    simpa using ro.nat_add_dvd_pow_add_pow (b^(r^j)) 1
  obtain ⟨U,eq⟩ := den
  have ud : U ∣ b^M+1 := eq ▸ dvd_mul_left U _
  have sX := Squarefree.squarefree_of_dvd big sqSeed
  have actual : 17^(d*r)+1=(17^d+1)*U := by rw [← mb,← db]; exact eq
  refine ⟨U,actual,Squarefree.squarefree_of_dvd ud sX,?_⟩
  intro q qm
  obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp qm
  have qx := qd.trans ud
  have qs := qx.trans big
  have no : ¬ q ∣ b^(r^j)+1 := fun dv =>
    Nat.squarefree_iff_prime_squarefree.mp sX q qp (eq ▸ Nat.mul_dvd_mul dv qd)
  have q2 : q≠2 := by
    intro e
    subst q
    apply no
    have bo : Odd b := (by decide : Odd 17).pow
    have z := Nat.odd_iff.mp (bo.pow (n:=r^j))
    omega
  have q17 : q ≠ 17 := fun v => no17 (v ▸ qs)
  have qn := (qp.dvd_mul.mp (qs.trans term)).resolve_left (fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp h))
  have inst : Fact (Nat.Prime q) := ⟨qp⟩
  let g := -(b : ZMod q)
  have test (c : ℕ) (co : Odd c) : g^c=1 ↔ q ∣ b^c+1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
    dsimp [g]
    rw [co.neg_pow]
    constructor <;> intro h <;> linear_combination -h
  have f := orderOf_dvd_of_pow_eq_one ((test M mo).mpr qx)
  obtain ⟨i,hi,v⟩ := (Nat.dvd_prime_pow rp).mp f
  have e : i=j+1 := by
    by_contra hn
    have dd : orderOf g ∣ r^j := v ▸ Nat.pow_dvd_pow r (by omega)
    obtain ⟨c,ec⟩ := dd
    apply no
    apply (test _ ro.pow).mp
    rw [ec,pow_mul,pow_orderOf_eq_one,one_pow]
  have ord : orderOf g=M := v.trans (congrArg (r^·) e)
  refine ⟨qp,q2,q17,qn,qs,?_⟩
  simpa only [g,b,M,Nat.cast_pow,Nat.cast_ofNat] using ord

private def seedChildren (n B : ℕ) : Finset ℕ :=
  (outsidePrimes n).filter (fun s => ∃ q ∈ ordinaryPrimes n, q ∣ B ∧ s ∣ q+1)

private lemma count_seed_orders {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17)
    (S : Finset ℕ) (f : ℕ → ℕ) (B : ℕ)
    (cover : ∀ M∈S, ∃ q ∈ ordinaryPrimes n, ∃ s∈outsidePrimes n, s∣q+1 ∧ f q=M ∧ q∣B) :
    S.card≤(seedChildren n B).card := by
  classical
  choose! Q hm W hw edge ord root using cover
  apply Finset.card_le_card_of_injOn (s:=S) (t:=seedChildren n B) W
    (fun x hx => Finset.mem_filter.mpr ⟨hw x hx,Q x,hm x hx,root x hx,edge x hx⟩)
  intro x hx y hy eq
  have same := source_unique h rep (hw x hx) (hm x hx) (hm y hy) (edge x hx) (eq ▸ edge y hy)
  exact (ord x hx).symm.trans (same ▸ ord y hy)
/-- A prime in the 17-seed has its entire odd successor outside the repeated prime 17.
The prime already belongs to its minimal dyadic component. -/
theorem unabsorbed_seventeen_root {n t w : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=17)
    (ee : n.factorization 17=2^t*w) (wo : Odd w) :
    ∃ q∈ordinaryPrimes n, q ∣ 17^(2^t)+1 ∧ q ∣ 17^(n.factorization 17)+1 ∧
      2^(t+1)∣q-1 ∧ ¬17∣q+1 := by
  classical
  let E := 2^t
  let V := (17^E+1)/2
  have od := Nat.odd_iff.mp ((by decide : Odd 17).pow (n:=E))
  have eq : 2*V=17^E+1 := by dsimp [V]; omega
  have ep : E≠0 := by dsimp [E]; positivity
  have h4 := (show 17 ≡ 1 [MOD 4] by decide).pow E
  change 17^E%4=1^E%4 at h4
  rw [one_pow] at h4
  have vo : V%2=1 := by omega
  have d17 := dvd_pow_self 17 ep
  have rem : V%17=9 := by omega
  have vz : V ≠ 0 := by omega
  have find : ∃ q∈V.primeFactors, ¬17∣q+1 := by
    by_contra! bad
    have all (q : ℕ) (hq : q∈V.primeFactors) : q^2 ≡ 1 [MOD 17] := by
      have hd := bad q hq
      have x : q%17=16 := by omega
      exact ((show q ≡ 16 [MOD 17] from x).pow 2).trans (by decide : 16^2 ≡ 1 [MOD 17])
    have modulus : V^2 ≡ 1 [MOD 17] := by
      rw [Nat.prod_primeFactors_pow_factorization vz,← Finset.prod_pow]
      apply Nat.ModEq.prod_one
      intro q hq
      rw [← pow_mul,Nat.mul_comm,pow_mul]
      simpa using (all q hq).pow (V.factorization q)
    have x := ((show V ≡ 9 [MOD 17] from rem).pow 2).symm.trans modulus
    exact (by decide : ¬ (9^2 ≡ 1 [MOD 17])) x
  obtain ⟨q,qm,no⟩ := find
  obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp qm
  have q2 : q≠2 := by rintro rfl; omega
  have q17 : q≠17 := by rintro rfl; omega
  have qx : q∣17^E+1 := (qd.mul_left 2).trans (eq ▸ dvd_refl _)
  have dn : 17^E+1∣17^(n.factorization 17)+1 := by
    rw [ee,pow_mul]; simpa [E] using wo.nat_add_dvd_pow_add_pow (17^E) 1
  have qs := qx.trans dn
  obtain ⟨zn,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' rep
  have term := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p)
    (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 17),zn,h.2.ne'⟩)
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h,Nat.add_comm 1 _] at term
  have qn := (qp.dvd_mul.mp (qs.trans term)).resolve_left
    (fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp h))
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt qp q2 qx
  exact ⟨q,ordinary_of_dvd h.2.ne' qp q2 q17 qn,qx,qs,⟨k,by rw [Nat.mul_comm]; omega⟩,no⟩

private lemma count_nearby_seed_orders {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ t, t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n ↔ t=17)
    (S : Finset ℕ) (f : ℕ → ℕ) (B L : ℕ)
    (cover : ∀ M∈S, ∃ q∈ordinaryPrimes n, ∃ s∈outsidePrimes n, s∣q+1 ∧ f q=M ∧ q∣B ∧ s≤L) :
    S.card ≤ ((seedChildren n B).filter (fun s => s ≤ L)).card := by
  classical
  choose! Q hQ W hW edge ord root size using cover
  apply Finset.card_le_card_of_injOn (s:=S) (t:=(seedChildren n B).filter (fun s => s≤L)) W
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hW x hx,Q x,hQ x hx,root x hx,edge x hx⟩,size x hx⟩)
  intro x hx y hy eq
  have same := source_unique h rep (hW x hx) (hQ x hx) (hQ y hy) (edge x hx) (eq ▸ edge y hy)
  exact (ord x hx).symm.trans (same ▸ ord y hy)

/-- Prime-power blocks with dyadic product at most X already have distinct
outside children of the 17 seed of size at most 17^X+2. -/
theorem seventeen_orders_in_prefix {n t w X : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17)
    (ev : Even (n.factorization 17)) (ee : n.factorization 17=2^t*w) (wo : Odd w) :
    (w.divisors.filter (fun M => IsPrimePow M ∧ 2^t*M≤X)).card ≤
      ((seedChildren n (17^(n.factorization 17)+1)).filter (fun s => s≤17^X+2)).card := by
  classical
  let f := fun q : ℕ => orderOf (-(17^(2^t) : ZMod q))
  let p0 := 2*17^(2^t)-1
  let S := w.divisors.filter (fun M => IsPrimePow M ∧ 2^t*M≤X)
  have bound {q s D : ℕ} (edge : s∣q+1) (div : q∣17^D+1) (small : D≤X) :
      s ≤ 17^X+2 := by
    have qbound := Nat.le_of_dvd (by positivity : 0 < 17^D+1) div
    have up := Nat.pow_le_pow_right (by decide : 0<17) small
    have sbound := Nat.le_of_dvd (Nat.succ_pos q) edge
    omega
  change S.card ≤ _
  by_cases available : S.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp available]
  obtain ⟨witness,hm⟩ := available
  obtain ⟨_,ppw,mX⟩ := Finset.mem_filter.mp hm
  have lim : 2^t ≤ X := (Nat.le_mul_of_pos_right _ ppw.one_lt.le).trans mX
  have sup : ∀ M ∈ S.erase (f p0), ∃ q ∈ ordinaryPrimes n, ∃ s ∈ outsidePrimes n, s ∣ q+1 ∧ f q=M ∧ q ∣ 17^(n.factorization 17)+1 ∧ s≤17^X+2 := by
    intro M hm
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hm
    obtain ⟨md,pp,cap⟩ := Finset.mem_filter.mp mem
    obtain ⟨r,k,rp,kp,ek⟩ := (isPrimePow_nat_iff M).mp pp
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
    obtain ⟨U,ue,sq,info⟩ := seventeen_component_profile h rep ee wo rp (ek ▸ (Nat.mem_divisors.mp md).1)
    let d := 2^t*r^j
    have dp : 0 < d := by dsimp [d]; exact Nat.mul_pos (by positivity) (pow_pos rp.pos _)
    have mix : ∃ q ∈ U.primeFactors, q+1 ≠ 2*17^((q+1).factorization 17) := by
      by_contra! pure
      by_cases z : j=0
      · have pivot := pure_component_pivot dp rp.one_lt ue sq pure
        have hm0 : p0 ∈ U.primeFactors := by simpa [d,p0,z] using pivot
        have ord := (info p0 hm0).2.2.2.2.2
        exact ne (ord.trans ek).symm
      · have rle : r ≤ d := calc
          r ≤ r^j := by simpa using Nat.pow_le_pow_right rp.pos (show 1 ≤ j by omega)
          _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
        obtain ⟨q,hq,bad⟩ := mixed_component_of_square dp rp.one_lt ue sq rle
        exact bad (pure q hq)
    obtain ⟨q,hq,mixed⟩ := mix
    obtain ⟨qp,q2,q17,qn,root,ord⟩ := info q hq
    have simple := ordinary_of_dvd h.2.ne' qp q2 q17 qn
    have q4 := root_mod_four (a:=2) qp q2 (by decide) ev (Or.inr root)
    obtain ⟨s,hs,edge⟩ := outside_child h rep simple q4 mixed
    have qsmall : q ∣ 17^(d*r)+1 := (Nat.dvd_of_mem_primeFactors hq).trans (ue ▸ dvd_mul_left _ _)
    have de : d*r=2^t*M := by rw [← ek,pow_succ]; dsimp [d]; ring
    exact ⟨q,simple,s,hs,edge,ord.trans ek,root,bound edge qsmall (de ▸ cap)⟩

  obtain ⟨q,qm,qx,qseed,_,n17⟩ := unabsorbed_seventeen_root h rep ee wo
  obtain ⟨qp,q2,q17,qn⟩ := ordinary_mem qm
  have q4 := root_mod_four (a:=2) qp q2 (by decide) ev (Or.inr qseed)
  have lost : q+1 ≠ 2*17^((q+1).factorization 17) := by
    rw [Nat.factorization_eq_zero_of_not_dvd n17,pow_zero,mul_one]
    have := qp.two_le
    omega
  obtain ⟨s,sm,ed⟩ := outside_child h rep qm q4 lost
  have ord : f q=1 := by
    have z := (ZMod.natCast_eq_zero_iff _ q).mpr qx
    push_cast at z
    have one : -(17^(2^t) : ZMod q)=1 := by linear_combination -z
    dsimp [f]
    rw [one,orderOf_one]
  have expand := count_nearby_seed_orders h rep (insert 1 (S.erase (f p0))) f (17^(n.factorization 17)+1) (17^X+2)
    (fun M hm => by
      rcases Finset.mem_insert.mp hm with same | pos
      · subst M
        exact ⟨q,qm,s,sm,ed,ord,qseed,bound ed qx lim⟩
      · exact sup M pos)
  have o : 1 ∉ S := fun hx => not_isPrimePow_one (Finset.mem_filter.mp hx).2.1
  rw [Finset.card_insert_of_notMem (fun hm => o (Finset.mem_of_mem_erase hm))] at expand
  change S.card ≤ _
  by_cases mem : f p0 ∈ S
  · rw [← Finset.card_erase_add_one mem]
    exact expand
  · rw [Finset.erase_eq_of_notMem mem] at expand
    omega

theorem local_seventeen_prime_powers {n t w X : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17) (ev : Even (n.factorization 17))
    (ee : n.factorization 17=2^t*w) (wo : Odd w) :
    (w.divisors.filter (fun M => IsPrimePow M ∧ 2^t*M≤X)).card ≤
      ((outsidePrimes n).filter (fun s => s≤17^X+2)).card := by
  apply (seventeen_orders_in_prefix h rep ev ee wo).trans
  apply Finset.card_le_card
  intro s hs
  obtain ⟨sm,le⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp sm).1,le⟩

theorem seventeen_orders_le_seed_children {n t w : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) (ev : Even (n.factorization 17))
    (ee : n.factorization 17=2^t*w) (wo : Odd w) :
    (w.divisors.filter IsPrimePow).card ≤ (seedChildren n (17^(n.factorization 17)+1)).card := by
  have bound := seventeen_orders_in_prefix (X:=2^t*w) h rep ev ee wo
  have same : w.divisors.filter (fun M => IsPrimePow M ∧ 2^t*M≤2^t*w) = w.divisors.filter IsPrimePow := by
    ext M
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,
      Nat.mul_le_mul_left _ (Nat.le_of_dvd wo.pos (Nat.mem_divisors.mp h.1).1)⟩⟩
  rw [same] at bound
  exact bound.trans (Finset.card_le_card (Finset.filter_subset _ _))

/-- Apart from one possible prime power, each prime power in the odd part of
the 17-exponent forces a distinct ordinary prime outside both divisor sums. -/
theorem exponent_seventeen_prime_powers {n t w : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17)
    (ev : Even (n.factorization 17)) (ee : n.factorization 17=2^t*w) (wo : Odd w) :
    (w.divisors.filter IsPrimePow).card ≤ (outsidePrimes n).card+1 := by
  have h17 := seventeen_orders_le_seed_children h rep ev ee wo
  have sub : seedChildren n (17^(n.factorization 17)+1) ⊆ outsidePrimes n := Finset.filter_subset _ _
  exact (h17.trans (Finset.card_le_card sub)).trans (Nat.le_succ _)

private lemma nilpotent_pow_linear {R : Type*} [CommRing R] {z : R} (zero : (z-1)^2=0) (i : ℕ) :
    z^i=1+(i:R)*(z-1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    linear_combination (i:R)*zero

private lemma nilpotent_geom_linear {R : Type*} [CommRing R] {z : R} (zero : (z-1)^2=0) (r : ℕ) :
    2*(∑ i ∈ Finset.range r,z^i)=2*(r:R)+(r:R)*((r:R)-1)*(z-1) := by
  induction r with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, nilpotent_pow_linear zero i,Nat.cast_succ]
    linear_combination ih

private lemma binary_block_geom (modulus : ℕ) {x r U : ℕ} (ro : Odd r) (eq : x^r+1=(x+1)*U) :
    (U : ZMod modulus) = ∑ i ∈ Finset.range r, (-(x : ZMod modulus))^i := by
  have eqi : (x:ℤ)^r+1=((x:ℤ)+1)*U := by exact_mod_cast eq
  have gs := geom_sum_mul (-(x:ℤ)) r
  rw [ro.neg_pow] at gs
  have same : (U:ℤ)=∑ i ∈ Finset.range r,(-(x:ℤ))^i := by
    apply mul_right_cancel₀ (show -(x:ℤ)-1 ≠ 0 by omega)
    linear_combination eqi - gs
  have cast := congrArg (Int.cast : ℤ → ZMod modulus) same
  push_cast at cast
  exact cast

/-- Consecutive components have different residues modulo 289 when
r is -1 modulo 17 and the common base has 17-adic distance one from -1. -/
theorem binary_consecutive_blocks_distinct {x r U V : ℕ} (ro : Odd r) (rr : r%17=16)
    (first : x^r+1=(x+1)*U) (next : (x^r)^r+1=(x^r+1)*V)
    (dvd : 17 ∣ x+1) (exact17 : ¬ 289 ∣ x+1) : ¬ U ≡ V [MOD 289] := by
  intro same
  let z : ZMod 289 := -(x:ZMod 289)
  have nil : (z-1)^2=0 := by
    obtain ⟨k,ek⟩ := dvd
    have eqk : (x:ZMod 289)+1=17*(k:ZMod 289) := by exact_mod_cast congrArg (fun n : ℕ => (n:ZMod 289)) ek
    change (-(x:ZMod 289)-1)^2=0
    rw [show -(x:ZMod 289)-1 = -((x:ZMod 289)+1) by ring,eqk]
    ring_nf
    rw [show (289 : ZMod 289)=0 by decide +kernel,mul_zero]
  have zr := nilpotent_pow_linear nil r
  have nilr : (z^r-1)^2=0 := by rw [zr]; linear_combination (r:ZMod 289)^2*nil
  have u := nilpotent_geom_linear nil r
  have v := nilpotent_geom_linear nilr r
  have gu := binary_block_geom 289 ro first
  have gv := binary_block_geom 289 ro next
  change (U:ZMod 289) = ∑ i ∈ Finset.range r,z^i at gu
  have ez : -((x^r:ℕ):ZMod 289)=z^r := by rw [Nat.cast_pow]; dsimp [z]; rw [ro.neg_pow]
  rw [ez] at gv
  rw [← gu] at u
  rw [← gv,zr] at v
  have eqUV : (U:ZMod 289) = (V:ZMod 289) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr same
  have zero : (r:ZMod 289)*((r:ZMod 289)-1)^2*(z-1)=0 := by
    linear_combination u - v - 2*eqUV
  have rpos : 1 ≤ r := by omega
  have mult : 289 ∣ (r*(r-1)^2)*(x+1) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast [Nat.cast_sub rpos]
    dsimp [z] at zero
    linear_combination -zero
  have cr : Nat.Coprime 17 r := (show Nat.Prime 17 by decide).coprime_iff_not_dvd.mpr (by omega)
  have cp : Nat.Coprime 17 (r-1) := (show Nat.Prime 17 by decide).coprime_iff_not_dvd.mpr (by omega)
  have cop : Nat.Coprime 289 (r*(r-1)^2) := (cr.mul_right (cp.pow_right 2)).pow_left 2
  exact exact17 (cop.dvd_of_dvd_mul_left mult)

/-- The distance of a geometric component from 1 has precisely the
17-adic valuation of r-1 for a base congruent to -1 modulo 17. -/
theorem binary_block_minus_one_valuation {x r U : ℕ} (xb : 1<x) (rb : 1<r)
    (ro : Odd r) (dvd : 17 ∣ x+1) (eq : x^r+1=(x+1)*U) :
    1<U ∧ padicValNat 17 (U-1)=padicValNat 17 (r-1) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨k,rfl⟩ := ro
  have kp : 0<k := by omega
  rw [pow_succ,pow_mul] at eq
  have px : 1<x^2 := Nat.one_lt_pow (by decide) xb
  have pxk : 1<(x^2)^k := Nat.one_lt_pow kp.ne' px
  have large := Nat.mul_lt_mul_of_pos_right pxk (by omega : 0<x)
  rw [one_mul] at large
  have ub : 1<U := by
    by_contra! sm
    have weak := Nat.mul_le_mul_left (x+1) sm
    rw [mul_one] at weak
    omega
  have eu : (x+1)*(U-1)=x*((x^2)^k-1) := by
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one,← eq,Nat.mul_comm x ((x^2)^k)]
    omega
  have nod : ¬17∣x := by omega
  have nd : ¬17∣x-1 := by omega
  have fact : x^2-1 = (x+1)*(x-1) := by simpa using Nat.pow_two_sub_pow_two x 1
  have d2 : 17∣x^2-1 := by rw [fact]; exact dvd.trans (dvd_mul_right _ _)
  have nd2 : ¬17 ∣ x^2 := fun h => nod ((show Nat.Prime 17 by decide).dvd_of_dvd_pow h)
  have lte := padicValNat.pow_sub_pow (p:=17) (x:=x^2) (y:=1)
    (by decide : Odd 17) px d2 nd2 kp.ne'
  rw [one_pow,fact,padicValNat.mul (by omega) (by omega),padicValNat.eq_zero_of_not_dvd nd] at lte
  have val := congrArg (padicValNat 17) eu
  rw [padicValNat.mul (by omega) (by omega),padicValNat.mul (by omega) (by omega),
    padicValNat.eq_zero_of_not_dvd nod] at val
  refine ⟨ub,?_⟩
  rw [show 2*k+1-1=2*k by omega, padicValNat.mul (by decide) kp.ne',
    padicValNat.eq_zero_of_not_dvd (by decide : ¬17∣2)]
  omega

private lemma binary_block_mod_seventeen {x r U : ℕ} (ro : Odd r) (dvd : 17∣x+1)
    (eq : x^r+1=(x+1)*U) : U%17=r%17 := by
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  push_cast at z
  have hz : -(x:ZMod 17)=1 := by linear_combination -z
  have s := binary_block_geom 17 ro eq
  rw [hz] at s
  have c : (U:ZMod 17) = (r:ZMod 17) := by simpa using s
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp c

private lemma pure_component_sign {U : ℕ} (sq : Squarefree U)
    (pure : ∀ q ∈ U.primeFactors,q+1=2*17^((q+1).factorization 17)) :
    U%289=1 ∨ U%289=288 := by
  classical
  have one (q : ℕ) (qh : q∈U.primeFactors) : (q:ZMod 289) = -1 := by
    let k := (q+1).factorization 17
    have qp := Nat.prime_of_mem_primeFactors qh
    have eq := pure q qh
    change q+1=2*17^k at eq
    have kp : 2≤k := by
      by_contra! small
      rcases (show k=0 ∨ k=1 by omega) with a | a
      · rw [a,pow_zero,mul_one] at eq; have := qp.two_le; omega
      · rw [a,pow_one] at eq
        have qeq : q=33 := by omega
        rw [qeq] at qp; exact (by decide : ¬Nat.Prime 33) qp
    have d : 289 ∣ q+1 := eq ▸ (Nat.pow_dvd_pow 17 kp).trans (dvd_mul_left _ _)
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr d
    push_cast at z
    linear_combination z
  have sprod := Nat.prod_primeFactors_of_squarefree sq
  have prod : (U:ZMod 289)=(-1)^U.primeFactors.card := calc
    _ = ∏ q ∈ U.primeFactors,(q:ZMod 289) := by
      have c := congrArg (Nat.cast : ℕ → ZMod 289) sprod.symm
      push_cast at c
      exact c
    _ = ∏ _q ∈ U.primeFactors,(-1:ZMod 289) := Finset.prod_congr rfl one
    _ = _ := by simp
  rcases Nat.even_or_odd U.primeFactors.card with eo | eo
  · left
    rw [eo.neg_one_pow] at prod
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (show (U:ZMod 289)=(1:ℕ) from prod)
  · right
    rw [eo.neg_one_pow] at prod
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (prod.trans (by decide : (-1:ZMod 289)=(288:ℕ)))

/-- The first binary component must contain a prime whose successor introduces
an ordinary odd prime factor. -/
theorem binary_first_mixed {r U : ℕ} (rb : 2 ≤ r) (eq : 16^r+1=17*U) (sq : Squarefree U) :
    ∃ q∈U.primeFactors,q+1 ≠ 2*17^((q+1).factorization 17) := by
  classical
  by_contra! pure
  have u1 : U ≡ 1 [MOD 32] := by
    rw [← Nat.prod_primeFactors_of_squarefree sq]
    apply Nat.ModEq.prod_one
    intro q hq
    have h := (show 17 ≡ 1 [MOD 16] by decide).pow ((q+1).factorization 17)
    simp only [one_pow] at h
    have p := pure q hq
    change 17^((q+1).factorization 17)%16=1 at h
    change q%32=1
    omega
  have div := (show 32 ∣ 16^2 by decide).trans (Nat.pow_dvd_pow 16 rb)
  change U%32=1 at u1
  omega

/-- For r=-1 modulo 17, at least one of two successive binary components
contains a prime whose successor is not twice a power of 17. -/
theorem binary_adjacent_mixed {x r U V : ℕ} (ro : Odd r) (rr : r%17=16)
    (first : x^r+1=(x+1)*U) (next : (x^r)^r+1=(x^r+1)*V)
    (dvd : 17∣x+1) (exact17 : ¬289∣x+1) (su : Squarefree U) (sv : Squarefree V) :
    (∃ q∈U.primeFactors,q+1 ≠ 2*17^((q+1).factorization 17)) ∨
    (∃ q∈V.primeFactors,q+1 ≠ 2*17^((q+1).factorization 17)) := by
  classical
  by_contra! all
  have u := binary_block_mod_seventeen ro dvd first
  have dv' : 17 ∣ x^r+1 := first ▸ dvd.mul_right _
  have v := binary_block_mod_seventeen ro dv' next
  have a := pure_component_sign su all.1
  have b := pure_component_sign sv all.2
  apply binary_consecutive_blocks_distinct ro rr first next dvd exact17
  change U%289=V%289
  omega

/-- Every binary component with r other than -1 modulo 17 has a mixed root. -/
theorem binary_nonnegative_mixed {x r U : ℕ} (xb : 1<x) (rp : r.Prime) (ro : Odd r)
    (rr : r%17 ≠ 16) (dvd : 17∣x+1) (eq : x^r+1=(x+1)*U) (sq : Squarefree U)
    (spacing : ∀ q∈U.primeFactors,r∣q-1) :
    ∃ q∈U.primeFactors,q+1 ≠ 2*17^((q+1).factorization 17) := by
  classical
  by_contra! pure
  have rem := binary_block_mod_seventeen ro dvd eq
  have sign := pure_component_sign sq pure
  have u1 : U%17=1 := by omega
  obtain ⟨ub,dist⟩ := binary_block_minus_one_valuation xb rp.one_lt ro dvd eq
  have h17 : Fact (Nat.Prime 17) := ⟨by decide⟩
  have factor : U^2-1 = (U-1)*(U+1) := by rw [Nat.mul_comm]; simpa using Nat.pow_two_sub_pow_two U 1
  let k := padicValNat 17 (r-1)
  have uv : padicValNat 17 (U^2-1)=k := by
    rw [factor,padicValNat.mul (by omega) (by omega),padicValNat.eq_zero_of_not_dvd (by omega : ¬17∣U+1)]
    simpa [k] using dist
  have pm := pure_component_pivot_general ub uv sq pure
  have sp := spacing _ pm
  have pp := (Nat.prime_of_mem_primeFactors pm).two_le
  have pos : 0<17^k := by positivity
  have kn : k ≠ 0 := by rintro h; rw [h,pow_zero] at pp; omega
  have dd : 17^k ∣ r-1 := (Nat.pow_dvd_iff_le_padicValNat (by decide : 17 ≠ 1)
    (show r-1 ≠ 0 by have := rp.two_le; omega)).mpr (le_refl _)
  have small := Nat.le_of_dvd (show 0<r-1 by have := rp.two_le; omega) dd
  have shape : 2*17^k-1-1=2*(17^k-1) := by omega
  rw [shape] at sp
  have ed := (rp.dvd_mul.mp sp).resolve_left (fun d => by
    have two := (Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp d
    have := Nat.odd_iff.mp ro
    omega)
  have lo := Nat.le_of_dvd (show 0<17^k-1 by have := Nat.one_lt_pow kn (by decide : 1<17); omega) ed
  omega

private lemma binary_shifted_pivot_impossible {r k : ℕ} (rp : r.Prime) (ro : Odd r)
    (hd : 17^k ∣ r-1) : ¬r ∣ 17^(1+k)-1 := by
  intro z
  by_cases kz : k=0
  · rw [kz] at z; norm_num at z
    have := rp.dvd_of_dvd_pow (show r ∣ 2^4 from z)
    have eq := (Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp this
    have := Nat.odd_iff.mp ro
    omega
  let H := 17^k
  have h : 17≤H := by dsimp [H]; simpa using Nat.pow_le_pow_right (by decide : 0<17) (by omega : 1≤k)
  have ho : Odd H := (show Odd 17 by decide).pow
  obtain ⟨l,el⟩ := hd
  change r-1=H*l at el
  have rb := rp.two_le
  have re : r=H*l+1 := by omega
  have ll : 2 ≤ l := by
    by_contra! small
    rcases (show l=0 ∨ l=1 by omega) with ee | ee
    · rw [ee,mul_zero] at el; omega
    · rw [ee,mul_one] at el
      have := Nat.odd_iff.mp ro
      have := Nat.odd_iff.mp ho
      omega
  rw [pow_add,pow_one] at z
  change r ∣ 17*H-1 at z
  have d : r ∣ (17*H-1)*l := z.mul_right _
  have eq : 17*r=(17*H-1)*l+(17+l) := by
    rw [re,Nat.sub_mul,one_mul]
    have hn := Nat.mul_le_mul_right l (show 1≤17*H by omega)
    rw [one_mul] at hn
    have rr : 17*(H*l+1)=17*H*l+17 := by ring
    omega
  have ds : r ∣ 17+l := (Nat.dvd_add_right d).mp (eq ▸ dvd_mul_left _ _)
  have bound := Nat.le_of_dvd (show 0<17+l by omega) ds
  nlinarith only [bound,re,Nat.mul_le_mul h ll,Nat.mul_le_mul_right l h,ll]

private lemma binary_base_context {i r j : ℕ} (ip : 0 < i) (ne : i≠2)
    (rp : r.Prime) (ro : Odd r) (r17 : r≠17) :
    let x : ℕ := 2^(2^i*r^j)
    1<x ∧ ¬17∣x ∧ ¬17∣x+1 ∧ padicValNat 17 (x^4-1)=1 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let s := r^j
  let x : ℕ := 2^(2^i*s)
  have sp : 0<s := pow_pos rp.pos _
  have xp : 1<x := Nat.one_lt_pow (by positivity : 2^i*s≠0) (by decide : 1<2)
  have ndiv : ¬17 ∣ x := fun h => (by decide : ¬17∣2) ((show Nat.Prime 17 by decide).dvd_of_dvd_pow h)
  have ns : ¬17∣s := fun h => r17 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 17) rp).mp
    ((show Nat.Prime 17 by decide).dvd_of_dvd_pow h)).symm
  have n1 : ¬17 ∣ x+1 := by
    by_cases one : i=1
    · have ed : x^2=16^s := by dsimp [x]; rw [one,← pow_mul]; rw [show 2^1*s*2=4*s by ring,pow_mul]; rfl
      have so : Odd s := ro.pow
      have per : ((16:ZMod 17)^s) = -1 := by rw [show (16:ZMod 17)=-1 by decide,so.neg_one_pow]
      intro d
      have z := (ZMod.natCast_eq_zero_iff _ _).mpr d
      push_cast at z
      have base : (x:ZMod 17) = -1 := by linear_combination z
      have cast := congrArg (Nat.cast : ℕ → ZMod 17) ed
      push_cast at cast
      rw [base,per] at cast
      exact (by decide : ¬ ((-1:ZMod 17)^2 = -1)) cast
    · have d8 : 8 ∣ 2^i := Nat.pow_dvd_pow 2 (by omega : 3≤ i)
      obtain ⟨l,el⟩ := d8
      have eq : x=256^(l*s) := by dsimp [x]; rw [el,Nat.mul_assoc,pow_mul]; rfl
      have v := (show 256 ≡ 1 [MOD 17] by decide).pow (l*s)
      simp only [one_pow,←eq] at v
      change x%17=1 at v
      omega
  refine ⟨xp,ndiv,n1,?_⟩
  let c := 2^(i-1)*s
  have cpos : 0<c := Nat.mul_pos (Nat.two_pow_pos _) sp
  have nc : ¬17 ∣ c := fun d => ((show Nat.Prime 17 by decide).dvd_mul.mp d).elim
    (fun bad => (by decide : ¬17∣2) ((show Nat.Prime 17 by decide).dvd_of_dvd_pow bad)) ns
  have eq : x^4=256^c := by
    have de : 2^i=2^(i-1)*2 := by rw [←pow_succ, Nat.sub_add_cancel (by omega : 1≤ i)]
    dsimp [x,c]
    rw [← pow_mul,de,show 2^(i-1)*2*s*4=8*(2^(i-1)*s) by ring,pow_mul]; rfl
  have lte := padicValNat.pow_sub_pow (p:=17) (x:=256) (y:=1)
    (by decide : Odd 17) (by decide) (by decide) (by decide) cpos.ne'
  rw [one_pow,padicValNat.eq_zero_of_not_dvd nc,add_zero] at lte
  change padicValNat 17 (x^4-1)=1
  rw [eq,lte]; decide +kernel

private lemma binary_good_component_residue {x r U : ℕ} (xb : 1<x) (ro : Odd r)
    (nd : ¬17∣x+1) (val : padicValNat 17 (x^4-1)=1)
    (eq : x^r+1=(x+1)*U) (sgn : U%289=1 ∨ U%289=288) : U%17=1 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  by_contra bad
  have um : U%17=16 := by omega
  have u : (U:ZMod 17) = -1 := ((ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (show U ≡ 16 [MOD 17] from um)).trans (by decide : ((16:ℕ):ZMod 17) = -1)
  have xp : 1<x^4 := Nat.one_lt_pow (by decide) xb
  have dv : 17 ∣ x^4-1 := (Nat.pow_dvd_iff_le_padicValNat (p:=17) (n:=x^4-1) (k:=1)
    (by decide) (by omega)).mpr (by omega)
  have xm : x^4 ≡ 1 [MOD 17] := (Nat.modEq_iff_dvd' xp.le).mpr dv |>.symm
  have pow4 : (x:ZMod 17)^4=1 := by
    have z := (ZMod.natCast_eq_natCast_iff _ _ _).mpr xm
    push_cast at z
    exact z
  have xr : (x:ZMod 17)^r=(x:ZMod 17)^(r%4) := by
    conv_lhs => rw [← Nat.div_add_mod r 4,pow_add,pow_mul,pow4,one_pow,one_mul]
  have ort := Nat.odd_iff.mp ro
  have ce := congrArg (Nat.cast : ℕ → ZMod 17) eq
  push_cast at ce
  rw [u,xr] at ce
  have nz : (x:ZMod 17)+1 ≠ 0 := fun h => nd ((ZMod.natCast_eq_zero_iff _ _).mp (by simpa using h))
  rcases (show r%4=1 ∨ r%4=3 by omega) with mod1 | mod3
  · rw [mod1,pow_one] at ce
    have z : (2:ZMod 17)*((x:ZMod 17)+1)=0 := by linear_combination ce
    exact nz ((mul_eq_zero.mp z).resolve_left (by decide))
  · rw [mod3] at ce
    have z : ((x:ZMod 17)+1)*((x:ZMod 17)+1)=0 := by
      linear_combination (x:ZMod 17)*ce - pow4
    exact (mul_eq_zero.mp z).elim nz nz

private lemma binary_shifted_component_val {x r U : ℕ} (xb : 1<x) (rb : 1<r)
    (nx : ¬17∣x) (nx1 : ¬17∣x+1) (vx4 : padicValNat 17 (x^4-1)=1)
    (eq : x^r+1=(x+1)*U) (u1 : U%17=1) :
    1<U ∧ padicValNat 17 (U-1)=1+padicValNat 17 (r-1) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  let y := x^(r-1)
  have x4 : 1<x^4 := Nat.one_lt_pow (by decide) xb
  have y1 : 1<y := Nat.one_lt_pow (by omega) xb
  have xr : x^r = x*y := by dsimp [y]; rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have ub : 1<U := by
    by_contra! small
    have a := Nat.mul_le_mul_left (x+1) small
    rw [mul_one] at a
    have b := Nat.mul_lt_mul_of_pos_left y1 (by omega : 0<x)
    rw [mul_one] at b
    rw [xr] at eq
    omega
  have eu : (x+1)*(U-1) = x*(y-1) := by
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one,←eq,xr]
    have b := Nat.mul_le_mul_left x y1.le
    rw [mul_one] at b
    omega
  have du : 17 ∣ (U-1) := by omega
  have dy' : 17 ∣ x*(y-1) := eu ▸ du.mul_left _
  have dy := ((show Nat.Prime 17 by decide).dvd_mul.mp dy').resolve_left nx
  have ny : ¬17 ∣ y := fun z => nx ((show Nat.Prime 17 by decide).dvd_of_dvd_pow z)
  have nx4 : ¬17 ∣ x^4 := fun z => nx ((show Nat.Prime 17 by decide).dvd_of_dvd_pow z)
  have dx4 : 17 ∣ x^4-1 := (Nat.pow_dvd_iff_le_padicValNat (p:=17) (n:=x^4-1) (k:=1)
    (by decide) (by omega)).mpr (by omega)
  have l1 := padicValNat.pow_sub_pow (p:=17) (x:=y) (y:=1) (by decide : Odd 17) y1 dy ny
    (by decide : (4:ℕ)≠0)
  have l2 := padicValNat.pow_sub_pow (p:=17) (x:=x^4) (y:=1) (by decide : Odd 17) x4 dx4 nx4
    (by omega : r-1 ≠ 0)
  rw [one_pow,padicValNat.eq_zero_of_not_dvd (by decide : ¬17∣4),add_zero] at l1
  rw [one_pow,vx4] at l2
  have ye : y^4=(x^4)^(r-1) := by dsimp [y]; rw [←pow_mul,←pow_mul,Nat.mul_comm]
  rw [ye] at l1
  have rel := congrArg (padicValNat 17) eu
  rw [padicValNat.mul (by omega) (by omega),padicValNat.mul (by omega) (by omega),
    padicValNat.eq_zero_of_not_dvd nx1,padicValNat.eq_zero_of_not_dvd nx] at rel
  exact ⟨ub,by omega⟩

/-- When the 2-adic valuation of a is different from 2, every primitive
binary component for an odd prime r other than 17 has a mixed root. -/
theorem binary_other_mixed {i r j U : ℕ} (ip : 0 < i) (ne : i≠2) (rp : r.Prime)
    (ro : Odd r) (r17 : r≠17) (eq : (2^(2^i*r^j))^r+1=(2^(2^i*r^j)+1)*U)
    (sq : Squarefree U) (spacing : ∀ q∈U.primeFactors,r∣q-1) :
    ∃ q∈U.primeFactors,q+1 ≠ 2*17^((q+1).factorization 17) := by
  classical
  by_contra! pure
  let x : ℕ := 2^(2^i*r^j)
  change x^r+1=(x+1)*U at eq
  obtain ⟨xb,nx,nx1,vx4⟩ := binary_base_context (j:=j) ip ne rp ro r17
  have ur := binary_good_component_residue xb ro nx1 vx4 eq (pure_component_sign sq pure)
  obtain ⟨ub,uval⟩ := binary_shifted_component_val xb rp.one_lt nx nx1 vx4 eq ur
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  let k := padicValNat 17 (r-1)
  have vplus : padicValNat 17 (U^2-1) = 1+k := by
    have fac : U^2-1=(U-1)*(U+1) := by rw [Nat.mul_comm]; simpa using Nat.pow_two_sub_pow_two U 1
    rw [fac,padicValNat.mul (by omega) (by omega),padicValNat.eq_zero_of_not_dvd (by omega : ¬17∣U+1)]
    simpa using uval
  have root := pure_component_pivot_general ub vplus sq pure
  have d := spacing _ root
  have positive : 0 < 17^(1+k) := by positivity
  have shape : 2*17^(1+k)-1-1=2*(17^(1+k)-1) := by omega
  rw [shape] at d
  have rd := (rp.dvd_mul.mp d).resolve_left (fun z => by
    have q := (Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp z
    have := Nat.odd_iff.mp ro
    omega)
  have kd : 17^k ∣ r-1 := (Nat.pow_dvd_iff_le_padicValNat (by decide : 17 ≠ 1)
    (show r-1 ≠ 0 by have := rp.two_le; omega)).mpr (le_refl _)
  exact binary_shifted_pivot_impossible rp ro kd rd

private lemma seventeen_divisor_of_odd_power {x r : ℕ} (rp : r.Prime) (ro : Odd r)
    (hd : 17 ∣ x^r+1) : 17 ∣ x+1 := by
  have f : Fact (Nat.Prime 17) := ⟨by decide⟩
  let g := -(x : ZMod 17)
  have root : g^r=1 := by
    have z := (ZMod.natCast_eq_zero_iff _ 17).mpr hd
    push_cast at z
    dsimp [g]
    rw [ro.neg_pow]
    linear_combination -z
  have nz : g≠0 := by intro z; rw [z,zero_pow rp.ne_zero] at root; exact zero_ne_one root
  have div := orderOf_dvd_of_pow_eq_one root
  have d16 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  have ord : orderOf g=1 := (Nat.dvd_prime rp).mp div |>.resolve_right (fun e => by
    rw [e] at d16
    have d := rp.dvd_of_dvd_pow (show r ∣ 2^4 from d16)
    have eq := (Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp d
    rw [eq] at ro
    exact (by decide : ¬Odd 2) ro)
  have one := pow_orderOf_eq_one g
  rw [ord,pow_one] at one
  apply (ZMod.natCast_eq_zero_iff _ 17).mp
  dsimp [g] at one
  push_cast
  linear_combination -one

private lemma general_binary_component {n i m r j : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=17)
    (hi : 0 < i) (ea : padicValNat 2 n=2^i*m) (mo : Odd m) (rp : r.Prime) (rd : r^(j+1) ∣ m) :
    let b : ℕ := 2^(2^i)
    let f := fun q : ℕ => orderOf (-(b : ZMod q))
    ∃ U : ℕ, let x := b^(r^j)
      x^r+1=(x+1)*U ∧ (r≠17 → Squarefree U) ∧
      (∀ q ∈ U.primeFactors, q≠17 → q ∈ ordinaryPrimes n ∧ q%4=1 ∧ r∣q-1 ∧ f q=r^(j+1)) ∧
      (r=17 → ∃ q ∈ U.primeFactors,q≠17) ∧ (r≠17 → ¬17∣U) := by
  classical
  let b := 2^(2^i)
  let x := b^(r^j)
  let M := r^(j+1)
  have rdm := (dvd_pow_self r (by omega : j+1≠0)).trans rd
  have ro := (Nat.odd_mul.mp (rdm.choose_spec ▸ mo)).1
  have bo : 1<b := Nat.one_lt_pow (by positivity : 2^i ≠ 0) (by decide)
  have xp : 1<x := Nat.one_lt_pow (pow_ne_zero _ rp.ne_zero) bo
  have powEq : b^M=x^r := by dsimp [M,x]; rw [pow_succ r j,pow_mul]
  have xb : x^r+1 ∣ 2^(padicValNat 2 n)+1 := by
    have dw := (Nat.odd_mul.mp (rd.choose_spec ▸ mo)).2
    rw [←powEq,ea,rd.choose_spec,←Nat.mul_assoc,pow_mul 2 ((2^i)*r^(j+1)) _,pow_mul 2 (2^i) _]
    simpa [b,M] using dw.nat_add_dvd_pow_add_pow (b^M) 1
  have dn := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h
  have term := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p)
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dn,h.2.ne'⟩)
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h,Nat.factorization_def n Nat.prime_two,Nat.add_comm 1 _] at term
  have ap : 0<padicValNat 2 n := ea ▸ Nat.mul_pos (by positivity) mo.pos
  have two := dvd_pow_self 2 ap.ne'
  have odd := Nat.odd_iff.mpr (by omega : (2^(padicValNat 2 n)+1)%2=1)
  have xn := xb.trans (odd.coprime_two_right.dvd_of_dvd_mul_left term)
  obtain ⟨U,eq⟩ : x+1 ∣ x^r+1 := by simpa using ro.nat_add_dvd_pow_add_pow x 1
  have ud : U ∣ x^r+1 := eq ▸ dvd_mul_left _ _
  have un := ud.trans xn
  have u2 : ¬2∣U := fun e => (show ¬2∣2^(padicValNat 2 n)+1 by omega) (e.trans (ud.trans xb))
  have pr : Nat.Prime 17 := by decide
  have no17 (ne : r≠17) : ¬17∣U := by
    intro v
    have base := seventeen_divisor_of_odd_power rp ro (v.trans ud)
    have modEq := binary_block_mod_seventeen ro base eq
    have rem := Nat.mod_eq_zero_of_dvd v
    change U%17=r%17 at modEq
    exact ne ((Nat.prime_dvd_prime_iff_eq pr rp).mp (Nat.dvd_of_mod_eq_zero (by omega))).symm
  have ordinarySquare {q : ℕ} (qp : q.Prime) (q2 : q≠2) (q17 : q≠17) : ¬ q*q ∣ x^r+1 :=
    fun d => q17 ((rep q).mp ⟨qp,q2,by simpa [pow_two] using d.trans xn⟩)
  have sq (ne : r≠17) : Squarefree U := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro q qp bad
    have qd := (dvd_mul_right q q).trans bad
    have s2 : q≠2 := fun e => u2 (e ▸ qd)
    have s17 : q≠17 := fun e => no17 ne (e ▸ qd)
    exact ordinarySquare qp s2 s17 (bad.trans ud))
  refine ⟨U,eq,sq,?_,?_,no17⟩
  · intro q hq ne
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
    have q2 : q≠2 := fun e => u2 (e ▸ qd)
    have forbid : ¬ q ∣ x+1 := fun z => ordinarySquare qp q2 ne (eq ▸ Nat.mul_dvd_mul z qd)
    have : Fact q.Prime := ⟨qp⟩
    let g := -(b : ZMod q)
    have criterion (v : ℕ) (vo : Odd v) : g^v=1 ↔ q ∣ b^v+1 := by
      rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
      dsimp [g]
      rw [vo.neg_pow]
      constructor <;> intro z <;> linear_combination -z
    have root := (criterion M ro.pow).mpr (powEq ▸ qd.trans ud)
    obtain ⟨v,vle,ord⟩ := (Nat.dvd_prime_pow rp).mp (orderOf_dvd_of_pow_eq_one root)
    have ve : v=j+1 := by
      by_contra n
      have dv : orderOf g ∣ r^j := ord ▸ Nat.pow_dvd_pow _ (by omega)
      exact forbid ((criterion _ ro.pow).mp (orderOf_dvd_iff_pow_eq_one.mp dv))
    rw [ve] at ord
    have gn : g≠0 := by intro z; rw [z,zero_pow (pow_ne_zero _ rp.ne_zero)] at root; exact zero_ne_one root
    have field := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one gn)
    rw [ord] at field
    have av : Even (padicValNat 2 n) := by rw [ea]; exact Even.mul_right (Even.pow_of_ne_zero (by decide : Even 2) hi.ne') _
    have q4 := root_mod_four (e:=2) qp q2 av (by decide) (Or.inl (qd.trans (ud.trans xb)))
    exact ⟨ordinary_of_dvd h.2.ne' qp q2 ne (qd.trans un),q4,(dvd_pow_self _ (by omega : j+1≠0)).trans field,ord⟩
  · intro r17
    have big : 17<U := by
      have expo : 32≤x^16 := (show 32≤2^16 by decide).trans (Nat.pow_le_pow_left (by omega : 2≤x) _)
      have size := Nat.mul_le_mul_right x expo
      rw [r17,pow_succ x 16] at eq
      nlinarith only [eq,size,xp]
    by_cases has : 17∣U
    · have dvdx := seventeen_divisor_of_odd_power rp ro (has.trans ud)
      have cop : ¬ 17∣x := fun d => by omega
      have fact : Fact (Nat.Prime 17) := ⟨pr⟩
      have lte := padicValNat.pow_add_pow (p:=17) (x:=x) (y:=1) (by decide : Odd 17) (by simpa using dvdx) cop ro
      rw [one_pow,eq,padicValNat.mul (by omega) (by omega),r17,padicValNat.self (by decide : 1<17)] at lte
      obtain ⟨v,hv⟩ := has
      have vp := Nat.minFac_prime (show v≠1 by omega)
      have vd := Nat.minFac_dvd v
      have vu : v ∣ U := hv ▸ dvd_mul_left _ _
      refine ⟨v.minFac,Nat.mem_primeFactors.mpr ⟨vp,vd.trans vu,by omega⟩,?_⟩
      intro e17
      rw [e17] at vd
      have dv : 17^2 ∣ U := hv ▸ Nat.mul_dvd_mul_left 17 vd
      have lim := (Nat.pow_dvd_iff_le_padicValNat (by decide : 17≠1) (by omega : U≠0)).mp dv
      omega
    · exact ⟨U.minFac,Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩,
        fun z => has (z ▸ Nat.minFac_dvd _)⟩

private lemma count_preceding_power_cut {m : ℕ} (Cut : ℕ → Prop) [DecidablePred Cut]
    (down : ∀ p q, p ≤ q → Cut q → Cut p) (Good : ℕ → Prop) [DecidablePred Good]
    (cover : ∀ r j : ℕ, r.Prime → r^(j+1)∣m →
      Good (r^(j+1)) ∨ (j≠0 ∧ Good (r^j))) :
    let S := m.divisors.filter (fun M => IsPrimePow M ∧ Cut M)
    S.card ≤ 2*((S.filter (Good)).card) := by
  classical
  let S := m.divisors.filter (fun M => IsPrimePow M ∧ Cut M)
  let G := S.filter (Good)
  let T := S.filter (fun M => ¬ Good M)
  have assign (M : ℕ) (ht : M∈T) : ∃ N∈G, N*N.minFac=M := by
    obtain ⟨ms,ng⟩ := Finset.mem_filter.mp ht
    have bad : ¬Good M := by simpa using ng
    obtain ⟨md,pp,cut⟩ := Finset.mem_filter.mp ms
    obtain ⟨r,k,rp,kp,ek⟩ := (isPrimePow_nat_iff M).mp pp
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
    have dv := (Nat.mem_divisors.mp md).1
    obtain ⟨nj,previous⟩ := (cover r j rp (ek ▸ dv)).resolve_left (fun e => bad (ek ▸ e))
    have rd := (Nat.pow_dvd_pow r (by omega : j≤j+1)).trans (ek ▸ dv)
    have goodmem : r^j ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨rd,(Nat.mem_divisors.mp md).2⟩,(isPrimePow_nat_iff _).mpr
        ⟨r,j,rp,by omega,rfl⟩,down _ _ (ek ▸ Nat.pow_le_pow_right rp.pos (by omega : j ≤ j+1)) cut⟩,by simpa using previous⟩
    exact ⟨r^j,goodmem,by rw [rp.pow_minFac nj,← pow_succ]; exact ek⟩
  choose! F hf using assign
  have le := Finset.card_le_card_of_injOn (s:=T) (t:=G) F (fun M h => (hf M h).1)
    (fun M h N k eq => (hf M h).2.symm.trans (eq ▸ (hf N k).2))
  have partition : G.card+T.card=S.card := Finset.card_filter_add_card_filter_not Good
  change S.card≤2*G.card
  omega


private lemma count_preceding_prime_powers {m : ℕ} (Good : ℕ → Prop) [DecidablePred Good]
    (cover : ∀ r j : ℕ, r.Prime → r^(j+1)∣m →
      Good (r^(j+1)) ∨ (j≠0 ∧ Good (r^j))) :
    let S := m.divisors.filter IsPrimePow
    S.card ≤ 2*((S.filter Good).card) := by
  simpa using count_preceding_power_cut (m:=m) (fun _ => True) (fun _ _ _ _ => trivial) Good cover

private lemma simple_seventeen_in_sixteen {r j : ℕ} (rp : r.Prime) (ro : Odd r) (nr : r≠17) :
    17∣16^(r^j)+1 ∧ ¬289∣16^(r^j)+1 := by
  refine ⟨by simpa using (ro.pow (n:=j)).nat_add_dvd_pow_add_pow 16 1,?_⟩
  intro hd
  have vv := (Nat.pow_dvd_iff_le_padicValNat (k:=2) (by decide : 17 ≠ 1)
    (by positivity : 16^(r^j)+1≠0)).mp hd
  have hp : Fact (Nat.Prime 17) := ⟨by decide⟩
  have lte := padicValNat.pow_add_pow (p:=17) (x:=16) (y:=1)
    (by decide : Odd 17) (by decide) (by decide) (ro.pow (n:=j))
  have rz := padicValNat.eq_zero_of_not_dvd
    (show ¬17∣r from fun z => nr ((Nat.prime_dvd_prime_iff_eq hp.out rp).mp z).symm)
  rw [one_pow,show 16+1=17 by decide,padicValNat.self (by decide : 1<17),padicValNat.pow,rz] at lte
  omega

private lemma binary_mixed_order_cover {n i m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=17) (hi : 0 < i)
    (ea : padicValNat 2 n=2^i*m) (mo : Odd m) :
    let b := (2:ℕ)^(2^i)
    let f := fun q : ℕ => orderOf (-(b : ZMod q))
    let Good := fun M : ℕ => ∃ q∈ordinaryPrimes n, ∃ s∈outsidePrimes n, s ∣ q+1 ∧ f q=M
    ∀ r j : ℕ, r.Prime → r^(j+1) ∣ m →
      Good (r^(j+1)) ∨ (i=2 ∧ j≠0 ∧ Good (r^j)) := by
  classical
  let b := (2:ℕ)^(2^i)
  let f := fun q : ℕ => orderOf (-(b : ZMod q))
  let Good := fun M : ℕ => ∃ q∈ordinaryPrimes n, ∃ s∈outsidePrimes n, s ∣ q+1 ∧ f q=M
  have pay {U M : ℕ} (info : ∀ q∈U.primeFactors, q≠17 → q∈ordinaryPrimes n ∧ q%4=1 ∧ f q=M)
      {q : ℕ} (hq : q∈U.primeFactors) (nz : q≠17) (mix : q+1 ≠ 2*17^((q+1).factorization 17)) : Good M := by
    obtain ⟨qm,q4,ord⟩ := info q hq nz
    obtain ⟨s,sm,edge⟩ := outside_child h rep qm q4 mix
    exact ⟨q,qm,s,sm,edge,ord⟩
  have cover (r j : ℕ) (rp : r.Prime) (rd : r^(j+1) ∣ m) :
      Good (r^(j+1)) ∨ (i=2 ∧ j≠0 ∧ Good (r^j)) := by
    obtain ⟨U,ue,sU,iU,unique,ban⟩ := general_binary_component h rep hi ea mo rp rd
    change (b^(r^j))^r+1=(b^(r^j)+1)*U at ue
    have get {q : ℕ} (hq : q∈U.primeFactors) (nq : q≠17) (mq : q+1≠2*17^((q+1).factorization 17)) : Good (r^(j+1)) :=
      pay (U:=U) (M:=r^(j+1)) (fun p hp np =>
        ⟨(iU p hp np).1,(iU p hp np).2.1,(iU p hp np).2.2.2⟩) hq nq mq
    by_cases r17 : r=17
    · obtain ⟨q,hq,nq⟩ := unique r17
      apply Or.inl
      apply get hq nq
      intro pure
      have de := (iU q hq nq).2.2.1
      rw [r17] at de
      have qp := (ordinary_mem (iU q hq nq).1).1
      have ql := qp.two_le
      have kv : (q+1).factorization 17 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by omega : ¬17 ∣ q+1)
      rw [kv,pow_zero,mul_one] at pure
      omega
    have rdiv := (dvd_pow_self r (by omega : j+1 ≠ 0)).trans rd
    have ro := (Nat.odd_mul.mp (rdiv.choose_spec ▸ mo)).1
    have nz (q : ℕ) (hq : q∈U.primeFactors) : q≠17 := by
      intro e
      exact ban r17 (e ▸ Nat.dvd_of_mem_primeFactors hq)
    have spacing := fun q hq => (iU q hq (nz q hq)).2.2.1
    have paid (mix : ∃ q∈U.primeFactors, q+1 ≠ 2*17^((q+1).factorization 17)) : Good (r^(j+1)) := by
      obtain ⟨q,hq,mq⟩ := mix
      exact get hq (nz q hq) mq
    by_cases ii : i=2
    · have b16 : b=16 := by simp [b,ii]
      rw [b16] at ue
      obtain ⟨xd,exact17⟩ := simple_seventeen_in_sixteen (j:=j) rp ro r17
      by_cases rr : r%17=16
      · cases j with
        | zero => exact Or.inl (paid (binary_first_mixed rp.two_le (by simpa using ue) (sU r17)))
        | succ j =>
          have prev := (Nat.pow_dvd_pow r (show j+1 ≤ j+1+1 by omega)).trans rd
          obtain ⟨V,ve,sv,iV,_,banV⟩ := general_binary_component h rep hi ea mo rp prev
          change (b^(r^j))^r+1=(b^(r^j)+1)*V at ve
          rw [b16] at ve
          obtain ⟨vd,ve17⟩ := simple_seventeen_in_sixteen (j:=j) rp ro r17
          have xeq : 16^(r^(j+1))=(16^(r^j))^r := by rw [pow_succ r j,pow_mul]
          rw [xeq] at ue
          rcases binary_adjacent_mixed ro rr ve ue vd ve17 (sv r17) (sU r17) with vmix | umix
          · obtain ⟨q,hq,qmix⟩ := vmix
            have nq : q≠17 := fun e => banV r17 (e ▸ Nat.dvd_of_mem_primeFactors hq)
            exact Or.inr ⟨ii,by omega,pay (U:=V) (M:=r^(j+1)) (fun p hp np =>
              ⟨(iV p hp np).1,(iV p hp np).2.1,(iV p hp np).2.2.2⟩) hq nq qmix⟩
          · exact Or.inl (paid umix)
      · exact Or.inl (paid (binary_nonnegative_mixed (Nat.one_lt_pow (pow_ne_zero j rp.ne_zero) (by decide))
          rp ro rr xd ue (sU r17) spacing))
    · exact Or.inl (paid (binary_other_mixed (i:=i) (j:=j) hi ii rp ro r17
        (by simpa only [b,pow_mul] using ue) (sU r17) spacing))
  exact cover

/-- Outside the 4 times odd case every prime-power block has a distinct
child. In that case every pair of successive blocks has at least one. -/
theorem two_orders_le_seed_children {n i m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=17) (hi : 0 < i)
    (ea : padicValNat 2 n=2^i*m) (mo : Odd m) :
    (m.divisors.filter IsPrimePow).card ≤ (if i=2 then 2 else 1)*(seedChildren n (2^(padicValNat 2 n)+1)).card := by
  classical
  let b := (2:ℕ)^(2^i)
  let f := fun q : ℕ => orderOf (-(b : ZMod q))
  let Good := fun M : ℕ => ∃ q∈ordinaryPrimes n, ∃ s∈outsidePrimes n, s ∣ q+1 ∧ f q=M
  have cover := binary_mixed_order_cover h rep hi ea mo
  let S := m.divisors.filter IsPrimePow
  have localize {M : ℕ} (hm : M∈S) (pd : Good M) : ∃ q ∈ ordinaryPrimes n,
      ∃ s ∈ outsidePrimes n, s ∣ q+1 ∧ f q=M ∧ q ∣ 2^(padicValNat 2 n)+1 := by
    obtain ⟨q,qm,s,sm,edge,ord⟩ := pd
    refine ⟨q,qm,s,sm,edge,ord,?_⟩
    obtain ⟨k,ek⟩ := (Nat.mem_divisors.mp (Finset.mem_filter.mp hm).1).1
    let g := -(b : ZMod q)
    have go : orderOf g=M := ord
    have power : g^m=1 := by rw [ek,pow_mul,← go,pow_orderOf_eq_one,one_pow]
    dsimp [g] at power
    rw [mo.neg_pow] at power
    rw [ea,pow_mul,← ZMod.natCast_eq_zero_iff]
    push_cast
    dsimp [b] at power
    push_cast at power
    linear_combination -power
  by_cases ii : i=2
  · rw [if_pos ii]
    have part := count_preceding_prime_powers Good (fun r j rp rd =>
      (cover r j rp rd).imp_right And.right)
    have count := count_seed_orders h rep (S.filter Good) f (2^(padicValNat 2 n)+1)
      (fun _ hm => localize (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2)
    exact part.trans (Nat.mul_le_mul_left 2 count)
  · rw [if_neg ii,one_mul]
    apply count_seed_orders h rep S f
    intro M hm
    apply localize hm
    obtain ⟨md,pp⟩ := Finset.mem_filter.mp hm
    obtain ⟨r,k,rp,kp,ek⟩ := (isPrimePow_nat_iff M).mp pp
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
    exact ek ▸ (cover r j rp (ek ▸ (Nat.mem_divisors.mp md).1)).resolve_right (fun p => ii p.1)

/-- The witnesses for small prime-power orders in the binary exponent occur
among the outside primes below the matching exponential size threshold. -/
theorem local_binary_prime_power_budget {n i m X : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=17) (hi : 0 < i)
    (ea : padicValNat 2 n=2^i*m) (mo : Odd m) :
    (m.divisors.filter (fun M => IsPrimePow M ∧ 2^i*M≤X)).card ≤
      2*((outsidePrimes n).filter (fun s => s≤17^X+2)).card := by
  classical
  let b := (2:ℕ)^(2^i)
  let f := fun q : ℕ => orderOf (-(b : ZMod q))
  let Good := fun M : ℕ => ∃ q∈ordinaryPrimes n, ∃ s∈outsidePrimes n, s∣q+1 ∧ f q=M
  let S := m.divisors.filter (fun M => IsPrimePow M ∧ 2^i*M≤X)
  let T := (outsidePrimes n).filter (fun s => s≤17^X+2)
  have cover := binary_mixed_order_cover h rep hi ea mo
  have part := count_preceding_power_cut (m:=m) (fun M => 2^i*M≤X)
    (fun _ _ le cap => (Nat.mul_le_mul_left _ le).trans cap) Good
    (fun r j rp rd => (cover r j rp rd).imp_right And.right)
  have pay (M : ℕ) (hm : M∈S.filter Good) :
      ∃ q∈ordinaryPrimes n, ∃ s∈T, s∣q+1 ∧ f q=M := by
    obtain ⟨ms,good⟩ := Finset.mem_filter.mp hm
    obtain ⟨dm,_,limit⟩ := Finset.mem_filter.mp ms
    obtain ⟨q,qm,s,sm,edge,eq⟩ := good
    have om := mo.of_dvd_nat (Nat.mem_divisors.mp dm).1
    have pow : (-(b:ZMod q))^M=1 := by rw [←eq]; exact pow_orderOf_eq_one _
    rw [om.neg_pow] at pow
    have qd : q ∣ 2^(2^i*M)+1 := by
      rw [pow_mul,←ZMod.natCast_eq_zero_iff]
      push_cast at pow ⊢
      dsimp [b] at pow
      push_cast at pow
      linear_combination -pow
    have ub := Nat.le_of_dvd (by positivity : 0 < 2^(2^i*M)+1) qd
    have d := Nat.le_of_dvd (Nat.succ_pos q) edge
    have ord := (Nat.pow_le_pow_right (by decide : 0<2) limit).trans
      (Nat.pow_le_pow_left (by decide : 2≤17) X)
    exact ⟨q,qm,s,Finset.mem_filter.mpr ⟨sm,by omega⟩,edge,eq⟩
  choose! Q qmem W wmem child order using pay
  have cnt := Finset.card_le_card_of_injOn (s:=S.filter Good) (t:=T) W wmem (by
    intro x hx y hy same
    have qeq := source_unique h rep (Finset.mem_filter.mp (wmem x hx)).1
      (qmem x hx) (qmem y hy) (child x hx) (same ▸ child y hy)
    exact (order x hx).symm.trans (qeq ▸ order y hy))
  exact part.trans (Nat.mul_le_mul_left 2 cnt)
/-- Outside the 4 times odd case every prime-power block has a distinct
child. In that case every pair of successive blocks has at least one. -/
theorem exponent_two_prime_powers_sharp {n i m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=17) (hi : 0 < i)
    (ea : padicValNat 2 n=2^i*m) (mo : Odd m) :
    (m.divisors.filter IsPrimePow).card ≤ (if i=2 then 2 else 1)*(outsidePrimes n).card := by
  have c := two_orders_le_seed_children h rep hi ea mo
  have sub : seedChildren n (2^(padicValNat 2 n)+1) ⊆ outsidePrimes n := Finset.filter_subset _ _
  exact c.trans (Nat.mul_le_mul_left _ (Finset.card_le_card sub))

/-- An outside prime supplied by the 2 seed cannot also be supplied by
the 17 seed. Its supplier is unique and the two seed terms are coprime. -/
theorem disjoint_seed_children {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) :
    Disjoint (seedChildren n (2^(padicValNat 2 n)+1))
      (seedChildren n (17^(n.factorization 17)+1)) := by
  have even := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h
  have pos := (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mp even
  rw [Nat.factorization_def n Nat.prime_two] at pos
  have cop := coprime_two_and_seventeen h rep pos
  apply Finset.disjoint_left.mpr
  intro s hx hy
  obtain ⟨sm,q,qm,qx,sq⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,t,tm,ty,st⟩ := Finset.mem_filter.mp hy
  have same := source_unique h rep sm qm tm sq st
  have dd := Nat.dvd_gcd qx (same ▸ ty)
  rw [cop.gcd_eq_one] at dd
  exact (ordinary_mem qm).1.not_dvd_one dd

/-- Counts from the two seed terms can be added using distinct outside
children, with a factor of two allowed for the binary blocks when i=2. -/
theorem joint_prime_power_count {n i m t w : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) (hi : 0 < i)
    (ea : padicValNat 2 n=2^i*m) (mo : Odd m) (ev : Even (n.factorization 17))
    (ee : n.factorization 17=2^t*w) (wo : Odd w) :
    let c := if i=2 then 2 else 1
    (m.divisors.filter IsPrimePow).card+c*(w.divisors.filter IsPrimePow).card ≤
      c*((seedChildren n (2^(padicValNat 2 n)+1)) ∪
          (seedChildren n (17^(n.factorization 17)+1))).card := by
  dsimp only
  rw [Finset.card_union_of_disjoint (disjoint_seed_children h rep),Nat.mul_add]
  exact Nat.add_le_add (two_orders_le_seed_children h rep hi ea mo)
    (Nat.mul_le_mul_left _ (seventeen_orders_le_seed_children h rep ev ee wo))

theorem exponent_two_prime_powers {n i m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=17) (hi : 0 < i)
    (ea : padicValNat 2 n=2^i*m) (mo : Odd m) :
    (m.divisors.filter IsPrimePow).card ≤ 2*(outsidePrimes n).card := by
  have k := exponent_two_prime_powers_sharp h rep hi ea mo
  split_ifs at k with i2
  · exact k
  · exact k.trans (Nat.mul_le_mul_right _ (by decide : 1≤2))

/-- A divisor is determined by the prime-power divisors it contains. -/
theorem divisors_card_le_two_pow_prime_powers (w : ℕ) :
    w.divisors.card ≤ 2^(w.divisors.filter IsPrimePow).card := by
  classical
  let T := w.divisors.filter IsPrimePow
  let F := fun x : ℕ => T.filter (fun d => d ∣ x)
  have reconstruct (x y : ℕ) (xw : x ∈ w.divisors) (same : F x ⊆ F y) : x ∣ y := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k pp pk
    cases k with
    | zero => simp
    | succ j =>
      have power : IsPrimePow (p^(j+1)) :=
        (isPrimePow_nat_iff _).mpr ⟨p,j+1,pp,Nat.succ_pos _,rfl⟩
      have dw : p^(j+1) ∈ w.divisors := Nat.mem_divisors.mpr
        ⟨pk.trans (Nat.mem_divisors.mp xw).1,(Nat.mem_divisors.mp xw).2⟩
      exact (Finset.mem_filter.mp (same (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨dw,power⟩,pk⟩))).2
  have cnt := Finset.card_le_card_of_injOn (s := w.divisors) (t := T.powerset) F
    (fun x _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _))
    (fun x hx y hy e => Nat.dvd_antisymm (reconstruct x y hx e.le) (reconstruct y x hy e.ge))
  simpa [T] using cnt

/-- The order attached to an odd prime dividing a sum b^n+1 has the exact
2-part twice the 2-part of n. Its odd part divides the odd part of n. -/
theorem root_order_class {b t w q : ℕ} (hb : 2 ≤ b) (wo : Odd w)
    (qp : q.Prime) (q2 : q ≠ 2) (hd : q ∣ b^(2^t*w)+1) :
    ∃ d ∈ w.divisors, let h := 2^(t+1)*d
      orderOf (b : ZMod q) = h ∧ h ∣ q-1 ∧ h < q ∧ q ≤ b^h := by
  let : Fact q.Prime := ⟨qp⟩
  let n := 2^t*w
  let g : ZMod q := b
  let h := orderOf g
  have nz : n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.two_pow_pos t) wo.pos)
  have neg : g^n = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at z
    change g^n+1=0 at z
    linear_combination z
  have gn : g ≠ 0 := by
    intro eq
    rw [eq,zero_pow nz] at neg
    exact one_ne_zero (by linear_combination neg)
  have full : h ∣ 2*n := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm,pow_mul,neg]; norm_num
  have no : ¬ h ∣ n := by
    rintro ⟨i,ei⟩
    have z := neg
    rw [ei,pow_mul,show g^h=1 from pow_orderOf_eq_one g,one_pow] at z
    have zz : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination z
    exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp zz))
  obtain ⟨k,ek⟩ := full
  have ko : Odd k := Nat.odd_iff.mpr (by
    by_contra! hh
    obtain ⟨j,ej⟩ : 2 ∣ k := by omega
    apply no
    refine ⟨j,?_⟩
    rw [ej] at ek
    nlinarith only [ek])
  let H := 2^(t+1)
  have fac : H*w=h*k := by
    change 2^(t+1)*w = h*k
    rw [pow_succ]
    dsimp [n] at ek
    nlinarith only [ek]
  have dst : H ∣ h := by
    have cp : Nat.Coprime H k := ko.coprime_two_left.pow_left _
    exact cp.dvd_of_dvd_mul_right (fac ▸ dvd_mul_right H w)
  obtain ⟨d,ed⟩ := dst
  have Hw : 0 < H := Nat.two_pow_pos _
  have wd : w=d*k := by
    apply Nat.eq_of_mul_eq_mul_left Hw
    simpa only [ed,Nat.mul_assoc] using fac
  have dmem : d ∈ w.divisors := Nat.mem_divisors.mpr ⟨⟨k,wd⟩,wo.pos.ne'⟩
  have field : h ∣ q-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one gn)
  have bound := Nat.le_of_dvd (show 0<q-1 by have := qp.two_le; omega) field
  have hp : 0<h := Nat.pos_of_dvd_of_pos field (by have := qp.two_le; omega)
  have big : 1<b^h := Nat.one_lt_pow (by omega) (by omega)
  have bp : g^h = 1 := pow_orderOf_eq_one g
  have div : q ∣ b^h-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (by omega),Nat.cast_pow,Nat.cast_one]
    change g^h-1=0
    rw [bp,sub_self]
  have qbound := Nat.le_of_dvd (show 0<b^h-1 by omega) div
  refine ⟨d,dmem,ed,?_,?_,?_⟩
  · exact ed ▸ field
  · exact ed ▸ (show h<q by omega)
  · exact ed ▸ (show q ≤ b^h by omega)

open Classical in
/-- A bound on the number of ordinary primes outside both terms bounds
the number of weights that are not of the form 2·17^k−1. -/
private lemma ordinary_exception_count {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=17)
    (av : Even (padicValNat 2 n)) (ev : Even (n.factorization 17)) :
    ((ordinaryPrimes n).filter (fun p => ¬∃ k : ℕ, p+1=2*17^k)).card ≤ 2*(outsidePrimes n).card := by
  classical
  let X := (ordinaryPrimes n).filter (fun p => ¬∃ k : ℕ, p+1=2*17^k)
  let S := X.filter (fun p => p ∉ outsidePrimes n)
  have sub : X ⊆ S ∪ outsidePrimes n := by
    intro p hp
    by_cases e : p ∈ outsidePrimes n
    · exact Finset.mem_union_right _ e
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,e⟩)
  have assign (q : ℕ) (hq : q ∈ S) : ∃ q' ∈ ordinaryPrimes n,
      ∃ s ∈ outsidePrimes n, s ∣ q'+1 ∧ id q'=q := by
    obtain ⟨hx,inside⟩ := Finset.mem_filter.mp hq
    obtain ⟨hm,neg⟩ := Finset.mem_filter.mp hx
    have root : q ∣ 2^(padicValNat 2 n)+1 ∨ q ∣ 17^(n.factorization 17)+1 := by
      by_contra! b
      exact inside (Finset.mem_filter.mpr ⟨hm,b⟩)
    obtain ⟨qp,q2,_,_⟩ := ordinary_mem hm
    obtain ⟨s,hs,dv⟩ := outside_child h rep hm (root_mod_four qp q2 av ev root)
      (fun e => neg ⟨_,e⟩)
    exact ⟨q,hm,s,hs,dv,rfl⟩
  have lim := count_supplied_orders h rep S id assign
  have z := (Finset.card_le_card sub).trans (Finset.card_union_le S (outsidePrimes n))
  change X.card ≤ _
  omega

private lemma general_balance_weights {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=z) :
    let a := padicValNat 2 n
    let e := n.factorization z
    let W := insert (2^a) (insert (z^e) ((n.primeFactors.erase 2).erase z))
    (∀ q ∈ W, 0<q) ∧ (∏ q ∈ W,(q+1))=2*∏q ∈ W,q ∧ (∏q ∈ W,q)=n := by
  classical
  let a := padicValNat 2 n
  let e := n.factorization z
  let P := (n.primeFactors.erase 2).erase z
  have mem {p : ℕ} (hp : p∈P) : p.Prime ∧ p≠2 ∧ p≠z ∧ p∣n := by
    obtain ⟨pz,hp⟩ := Finset.mem_erase.mp hp
    obtain ⟨p2,hp⟩ := Finset.mem_erase.mp hp
    obtain ⟨pp,pn,_⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨pp,p2,pz,pn⟩
  have pr : Nat.Prime z := ((rep z).mpr rfl).1
  have z2 : z ≠ 2 := ((rep z).mpr rfl).2.1
  have twoZ : ¬ 2 ∣ z := fun dv => z2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp dv).symm
  have hd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h
  have ap := (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mp hd
  rw [Nat.factorization_def n Nat.prime_two] at ap
  change 1≤a at ap
  have ep := (pr.pow_dvd_iff_le_factorization h.2.ne').mp ((rep z).mpr rfl).2.2
  change 2≤e at ep
  have m2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,h.2.ne'⟩
  obtain ⟨zn,simple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' rep
  have mz : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨pr,zn,h.2.ne'⟩
  obtain ⟨_,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h mz z2 simple
  have setEq : (n.primeFactors.erase 2).filter (fun t => t ∉ ({z} : Finset ℕ))=P := by
    ext t; simp [P,and_comm]
  rw [setEq,Nat.factorization_def n Nat.prime_two] at E
  change (2^a+1)*(1+z^e)*(∏p ∈ P,(p+1))=2^(a+1)*z^e*∏p ∈ P,p at E
  have two : 2 ∣ 2^a := dvd_pow_self _ (by omega)
  have zd : z ∣ z^e := dvd_pow_self _ (by omega)
  have noz : z^e ∉ P := by
    intro hm
    obtain ⟨qp,_,ne,_⟩ := mem hm
    exact ne ((Nat.prime_dvd_prime_iff_eq pr qp).mp zd).symm
  have no2 : 2^a ∉ insert (z^e) P := by
    intro hm
    rcases Finset.mem_insert.mp hm with eq | hm2
    · have bad := Nat.prime_two.dvd_of_dvd_pow (eq ▸ two)
      exact twoZ bad
    · obtain ⟨qp,ne,_,_⟩ := mem hm2
      exact ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two qp).mp two).symm
  change (∀ q ∈ insert (2^a) (insert (z^e) P), 0<q) ∧ _
  refine ⟨?_,?_,?_⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | rest
    · positivity
    rcases Finset.mem_insert.mp rest with rfl | rest
    · exact pow_pos pr.pos _
    exact (mem rest).1.pos
  · change (∏ q ∈ insert (2^a) (insert (z^e) P),(q+1))=2*∏q ∈ insert (2^a) (insert (z^e) P),q
    simp only [Finset.prod_insert no2,Finset.prod_insert noz]
    rw [pow_succ] at E
    linear_combination E
  · change (∏q ∈ insert (2^a) (insert (z^e) P),q)=n
    rw [Finset.prod_insert no2,Finset.prod_insert noz]
    have eqS : n.primeFactors=insert 2 (insert z P) := by
      change n.primeFactors=insert 2 (insert z ((n.primeFactors.erase 2).erase z))
      rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨z2,mz⟩),Finset.insert_erase m2]
    have n2 : 2 ∉ insert z P := by simp [P,Ne.symm z2]
    have nz : z ∉ P := by simp [P]
    have product := (Nat.prod_primeFactors_pow_factorization h.2.ne').symm
    rw [eqS,Finset.prod_insert n2,Finset.prod_insert nz,Nat.factorization_def n Nat.prime_two] at product
    convert product using 2
    apply congrArg (z^e*·)
    apply Finset.prod_congr rfl
    intro q hq
    obtain ⟨qp,q2,qz,qn⟩ := mem hq
    rw [simple _ (Nat.mem_primeFactors.mpr ⟨qp,qn,h.2.ne'⟩) q2 qz,pow_one]

private lemma balance_weights {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=17) :
    let a := padicValNat 2 n
    let e := n.factorization 17
    let W := insert (2^a) (insert (17^e) (ordinaryPrimes n))
    (∀ q ∈ W, 0<q) ∧ (∏ q ∈ W,(q+1))=2*∏q ∈ W,q ∧ (∏q ∈ W,q)=n := by
  exact general_balance_weights h rep

/-- If a new weight must appear just past each breached cutoff, and one
small representative bounds its entire class, a finite number of classes
bounds every weight. The bound depends only on the rank and the cutoff rule. -/
theorem bound_of_weight_classes (N C : ℕ) : ∃ U : ℕ, ∀ (W : Finset ℕ) (label : ℕ → ℕ),
    (W.image label).card ≤ N →
    (∀ x ∈ W, ∀ y ∈ W, label x=label y → y ≤ 17^x) →
    (∀ K : ℕ, (∃ y ∈ W, K<y) → ∃ x ∈ W, K<x ∧ x≤2*C*K.factorial+1) →
    ∀ w ∈ W, w≤U := by
  classical
  let step := fun K : ℕ => K+17^(2*C*K.factorial+1)
  let F : ℕ → ℕ → ℕ := Nat.rec (fun K => K) (fun _ f K => f (step K))
  have growth (i K : ℕ) : K ≤ F i K := by
    induction i generalizing K with
    | zero => rfl
    | succ i ih =>
      change K ≤ F i (step K)
      exact (Nat.le_add_right _ _).trans (ih _)
  refine ⟨F N 1,?_⟩
  intro W label rank same gap
  have run (i : ℕ) (T : Finset ℕ) (K : ℕ) (count : T.card ≤ i)
      (done : ∀ x ∈ W, label x ∉ T → x ≤ K) : ∀ x ∈ W, x ≤ F i K := by
    induction i generalizing T K with
    | zero =>
      have empty := Finset.card_eq_zero.mp (by omega : T.card=0)
      exact fun x hx => done x hx (by simp [empty])
    | succ i ih =>
      by_cases small : ∀ x ∈ W, x ≤ K
      · exact fun x hx => (small x hx).trans (growth (i+1) K)
      push Not at small
      obtain ⟨x,hx,kx,xb⟩ := gap K small
      have xt : label x ∈ T := by by_contra h; have := done x hx h; omega
      change ∀ y ∈ W, y ≤ F i (step K)
      apply ih (T.erase (label x)) (step K)
      · have := Finset.card_erase_of_mem xt
        omega
      intro y hy notin
      by_cases eq : label y = label x
      · have bound := (same x hx y hy eq.symm).trans (Nat.pow_le_pow_right (by decide : 0<17) xb)
        exact bound.trans (Nat.le_add_left _ _)
      · have yt : label y ∉ T := fun yy => notin (Finset.mem_erase.mpr ⟨eq,yy⟩)
        exact (done y hy yt).trans (Nat.le_add_right _ _)
  exact run N (W.image label) 1 rank (fun x hx ne => (ne (Finset.mem_image_of_mem label hx)).elim)

/-- Uniform reciprocal tail of the distinct pure successors. No bound on
their number is needed. -/
theorem pure_successor_tail {S : Finset ℕ} {K : ℕ} (high : ∀ q ∈ S, K<q)
    (pure : ∀ q ∈ S, ∃ k : ℕ, q+1=2*17^k) :
    (K:ℚ)*(∑ q ∈ S,1/((q:ℚ)+1))≤2 := by
  classical
  by_cases ne : S.Nonempty
  · choose! k hk using pure
    obtain ⟨z,hz,low⟩ := S.exists_min_image k ne
    let f := fun q => k q - k z
    have inj : Set.InjOn f (S:Set ℕ) := by
      intro q hq p hp eq
      have lq := low q hq
      have lp := low p hp
      change k q - k z = k p - k z at eq
      have es : k q=k p := by omega
      have a := hk q hq
      have b := hk p hp
      rw [es] at a
      omega
    have ratio (q : ℕ) (hq : q ∈ S) : ((z:ℚ)+1)*(1/((q:ℚ)+1)) = (1/17:ℚ)^(f q) := by
      have diff : k z + f q = k q := by dsimp [f]; have := low q hq; omega
      have eq : q+1=(z+1)*17^(f q) := by
        rw [hk q hq,hk z hz,Nat.mul_assoc,←pow_add,diff]
      have r : (q:ℚ)+1=((z:ℚ)+1)*17^(f q) := by exact_mod_cast eq
      rw [r,one_div,one_div,inv_pow]
      field_simp
    let T := S.image f
    have sub : T ⊆ Finset.range (T.sup id+1) := by
      intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hj))
    have g := geom_sum_mul (1/17:ℚ) (T.sup id+1)
    have pos : 0 ≤ (1/17:ℚ)^(T.sup id+1) := by positivity
    calc
      (K:ℚ)*(∑ q ∈ S,1/((q:ℚ)+1)) ≤ ((z:ℚ)+1)*(∑ q ∈ S,1/((q:ℚ)+1)) := by
        apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun q _ => by positivity))
        exact_mod_cast (show K ≤ z+1 by have := high z hz; omega)
      _ = ∑ q ∈ S, (1/17:ℚ)^(f q) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl ratio
      _ = ∑ j ∈ T, (1/17:ℚ)^j := (Finset.sum_image (f:=fun j => (1/17:ℚ)^j) inj).symm
      _ ≤ ∑ j ∈ Finset.range (T.sup id+1), (1/17:ℚ)^j :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ ≤ 2 := by linarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

private lemma weight_loss (S : Finset ℕ) :
    1-(∑ x ∈ S,1/((x:ℚ)+1)) ≤ ∏ x ∈ S, (x:ℚ)/((x:ℚ)+1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert w T no ih =>
    rw [Finset.sum_insert no,Finset.prod_insert no]
    let sum := ∑ x ∈ T,1/((x:ℚ)+1)
    change 1-sum ≤ _ at ih
    have spos : 0≤ sum := Finset.sum_nonneg (fun x _ => by positivity)
    have ratio : (w:ℚ)/((w:ℚ)+1)=1-1/((w:ℚ)+1) := by
      field_simp
      ring
    have p := mul_le_mul_of_nonneg_left ih (by positivity : 0≤(w:ℚ)/((w:ℚ)+1))
    apply le_trans _ p
    change 1-(1/((w:ℚ)+1)+sum)≤_
    rw [ratio]
    nlinarith [mul_nonneg spos (by positivity : 0≤1/((w:ℚ)+1))]

private lemma next_weight_from_small_tail {W : Finset ℕ} (G : ℕ → ℕ) (pos : ∀ w ∈ W, 0<w)
    (balance : (∏ w ∈ W,(w+1))=2*∏ w ∈ W,w)
    (tail : ∀ K : ℕ, (2*(K.factorial:ℚ))*(∑ w ∈ W.filter (fun w => G K<w),1/((w:ℚ)+1))<1)
    (K : ℕ) (large : ∃ w ∈ W, K<w) : ∃ x ∈ W, K<x ∧ x≤G K := by
  classical
  let A := W.filter (fun x => x≤K)
  let T := W.filter (fun x => ¬x≤K)
  let D := ∏ x ∈ A,x
  let V := ∏ x ∈ A,(x+1)
  let L := ∏ x ∈ T,x
  let M := ∏ x ∈ T,(x+1)
  have dpos : 0<D := Finset.prod_pos (fun x hx => pos x (Finset.mem_filter.mp hx).1)
  have mpos : 0<M := Finset.prod_pos (s:=T) (f:=fun x : ℕ => x+1) (fun x _ => Nat.succ_pos x)
  have asplit : D*L = ∏ x ∈ W,x := Finset.prod_filter_mul_prod_filter_not _ _ _
  have vsplit : V*M = ∏ x ∈ W,(x+1) := Finset.prod_filter_mul_prod_filter_not W (fun x => x≤K) (fun x => x+1)
  have exactN : V*M = (2*D)*L := by rw [vsplit,balance,←asplit,Nat.mul_assoc]
  have ne : T.Nonempty := by
    obtain ⟨x,hx,big⟩ := large
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,by omega⟩⟩
  have lt : L<M := Finset.prod_lt_prod_of_nonempty (s:=T) (f:=id) (g:=fun x => x+1)
    (fun x hx => pos x (Finset.mem_filter.mp hx).1) (fun x _ => Nat.lt_succ_self x) ne
  have low : V+1 ≤ 2*D := by
    by_contra! bad
    have clash := calc
      (2*D)*L < (2*D)*M := Nat.mul_lt_mul_of_pos_left lt (by positivity)
      _ ≤ V*M := Nat.mul_le_mul_right M (by omega)
    omega
  have eqQ : (V:ℚ)*(M:ℚ)=(2*(D:ℚ))*(L:ℚ) := by exact_mod_cast exactN
  have ratio : (V:ℚ)=2*(D:ℚ)*(∏x ∈ T,(x:ℚ)/((x:ℚ)+1)) := by
    rw [Finset.prod_div_distrib]
    have u : (∏x ∈ T,(x:ℚ))=(L:ℚ) := by simp [L]
    have v : (∏x ∈ T,((x:ℚ)+1))=(M:ℚ) := by simp [M]
    rw [u,v,← mul_div_assoc]
    apply (eq_div_iff (by exact_mod_cast mpos.ne' : (M:ℚ) ≠ 0)).mpr
    exact eqQ
  let st := ∑x ∈ T,1/((x:ℚ)+1)
  have loss := mul_le_mul_of_nonneg_left (weight_loss T) (by positivity : 0≤2*(D:ℚ))
  rw [←ratio] at loss
  change 2*(D:ℚ)*(1-st) ≤ (V:ℚ) at loss
  have lowQ : (V:ℚ)+1 ≤ 2*(D:ℚ) := by exact_mod_cast low
  have gap : 1≤ (2*(D:ℚ))*st := by nlinarith only [loss,lowQ]
  have sub : A ⊆ Finset.Ico 1 (K+1) := by
    intro x hx
    obtain ⟨wx,kx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_Ico.mpr ⟨pos x wx,by omega⟩
  have div := Finset.prod_dvd_prod_of_subset _ _ (fun x:ℕ => x) sub
  rw [Finset.prod_Ico_id_eq_factorial] at div
  have du : (D:ℚ)≤(K.factorial:ℚ) := by exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos K) div
  let H := G K
  by_contra! fail
  have inc : T ⊆ W.filter (fun x => H<x) := by
    intro x hx
    obtain ⟨hw,ht⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hw,fail x hw (by omega)⟩
  let sh := ∑x ∈ W.filter (fun x => H<x),1/((x:ℚ)+1)
  have le : st ≤ sh := Finset.sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => by positivity)
  have big : 1≤(2*(K.factorial:ℚ))*sh := gap.trans
    (mul_le_mul (by linarith : 2*(D:ℚ)≤2*K.factorial) le
      (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity))
  exact (not_lt_of_ge big) (tail K)

/-- A candidate with an unaccounted weight past K must have one before the
next cutoff. The integer gap in the partial divisor-sum product is at least one. -/
theorem weight_gap_of_uniform_tail {W : Finset ℕ} {C : ℕ} (pos : ∀ w ∈ W, 0<w)
    (balance : (∏ w ∈ W,(w+1)) = 2*∏ w ∈ W,w)
    (tail : ∀ H : ℕ, (H:ℚ)*(∑ w ∈ W.filter (fun w => H<w),1/((w:ℚ)+1))≤C)
    (K : ℕ) (large : ∃ w ∈ W, K<w) :
    ∃ x ∈ W, K<x ∧ x≤2*C*K.factorial+1 := by
  classical
  let G := fun k : ℕ => 2*C*k.factorial+1
  apply next_weight_from_small_tail G pos balance _ K large
  intro k
  let sh := ∑ x ∈ W.filter (fun x => G k<x),1/((x:ℚ)+1)
  change 2*(k.factorial:ℚ)*sh<1
  by_contra! big
  have te : (G k:ℚ)*sh≤C := tail (G k)
  have up := mul_le_mul_of_nonneg_left te (by positivity : 0≤2*(k.factorial:ℚ))
  have dn := mul_le_mul_of_nonneg_left big (by positivity : 0≤(G k:ℚ))
  have hh : (G k:ℚ)=2*(C:ℚ)*(k.factorial:ℚ)+1 := by dsimp [G]; push_cast; ring
  nlinarith only [dn,up,hh]

open Classical in
/-- Rank and the number of exceptions suffice for a uniform bound on a
balanced set of prime-power weights. -/
theorem bounded_balanced_weight_classes (N E : ℕ) : ∃ U : ℕ, ∀ (W : Finset ℕ) (label : ℕ → ℕ),
    (∀ q ∈ W, 0<q) → (∏ q ∈ W,(q+1))=2*∏ q ∈ W,q →
    (W.image label).card ≤ N →
    (W.filter (fun q => ¬ ∃ k : ℕ, q+1=2*17^k)).card ≤ E →
    (∀ x ∈ W, ∀ y ∈ W, label x=label y → y ≤ 17^x) → ∀ q ∈ W, q≤U := by
  classical
  obtain ⟨U,bound⟩ := bound_of_weight_classes N (E+2)
  refine ⟨U,?_⟩
  intro W label pos bal rank exceptions same
  apply bound W label rank same
  apply weight_gap_of_uniform_tail pos bal
  intro H
  let T := W.filter (fun q => H<q)
  let pure := fun q : ℕ => ∃ k : ℕ,q+1=2*17^k
  let S := T.filter pure
  let M := T.filter (fun q => ¬ pure q)
  have sumsplit : (∑ q ∈ S,1/((q:ℚ)+1)) + (∑ q ∈ M,1/((q:ℚ)+1)) =
      ∑ q ∈ T,1/((q:ℚ)+1) := Finset.sum_filter_add_sum_filter_not _ _ _
  have b := pure_successor_tail (S:=S) (K:=H)
    (fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2)
    (fun _ h => (Finset.mem_filter.mp h).2)
  have exc : M.card ≤ E := by
    apply (Finset.card_le_card (show M ⊆ W.filter (fun q => ¬ ∃ k : ℕ,q+1=2*17^k) by
      intro q hq
      obtain ⟨ht,hm⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,hm⟩)).trans exceptions
  have mx : (H:ℚ)*(∑ q ∈ M,1/((q:ℚ)+1)) ≤ (E:ℚ) := calc
    _ = ∑ q ∈ M, (H:ℚ)/((q:ℚ)+1) := by simp [Finset.mul_sum,div_eq_mul_inv]
    _ ≤ ∑ _q ∈ M, (1:ℚ) := by
      apply Finset.sum_le_sum
      intro q hq
      apply (div_le_one (by positivity)).mpr
      have low := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      exact_mod_cast (show H≤q+1 by omega)
    _ ≤ _ := by simpa using (show (M.card:ℚ) ≤ (E:ℚ) by exact_mod_cast exc)
  change (H:ℚ)*(∑ q ∈ T,1/((q:ℚ)+1))≤↑(E+2)
  rw [←sumsplit,mul_add]
  push_cast
  linarith

private lemma geometric_four (S : Finset ℕ) : (∑ i ∈ S,(3/4:ℚ)^i) ≤ 4 := by
  let m := S.sup id+1
  have sub : S ⊆ Finset.range m := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi))
  have s := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => (3/4:ℚ)^i) sub
    (fun _ _ _ => by positivity)
  have g := geom_sum_mul (3/4:ℚ) m
  have p : 0≤(3/4:ℚ)^m := by positivity
  linarith

private lemma terminal_dyadic_weight {z : ℕ} (zlo : 2≤z) (S : Finset ℕ) (pos : ∀ p ∈ S, 2<p)
    (form : ∀ p ∈ S, ∃ u k : ℕ, p+1=2^(u+1)*z^k) :
    (∑ p ∈ S,(3/4:ℚ)^(p-1).log2) ≤ 16 := by
  classical
  choose! u k shape using form
  let code := fun p : ℕ => (u p,k p)
  have inj : Set.InjOn code (S:Set ℕ) := by
    intro x hx y hy eq
    have a : u x=u y := congrArg Prod.fst eq
    have b : k x=k y := congrArg Prod.snd eq
    have z := shape x hx
    rw [a,b,←shape y hy] at z
    omega
  have weight (p : ℕ) (hp : p ∈ S) :
      (3/4:ℚ)^(p-1).log2 ≤ (3/4:ℚ)^(u p)*(3/4:ℚ)^(k p) := by
    have pp := pos p hp
    have sh : p+1 = 2*(2^(u p)*z^(k p)) := by rw [shape p hp,pow_succ]; ring
    have lower : 2^(u p+k p) ≤ p-1 := calc
      _ = 2^(u p)*2^(k p) := pow_add _ _ _
      _ ≤ 2^(u p)*z^(k p) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left zlo _)
      _ ≤ _ := by omega
    rw [←pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      ((Nat.le_log2 (by omega : p-1≠0)).mpr lower)
  let A := S.image u
  let B := S.image k
  let f := fun z : ℕ × ℕ => (3/4:ℚ)^z.1*(3/4:ℚ)^z.2
  have sub : S.image code ⊆ A ×ˢ B := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,Finset.mem_image_of_mem _ hp⟩
  calc
    _ ≤ ∑ p ∈ S,f (code p) := Finset.sum_le_sum weight
    _ = ∑ z ∈ S.image code,f z := (Finset.sum_image inj).symm
    _ ≤ ∑ z ∈ A ×ˢ B,f z := Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun z _ _ => by dsimp [f]; positivity)
    _ = (∑ i ∈ A,(3/4:ℚ)^i)*(∑ j ∈ B,(3/4:ℚ)^j) := by
      rw [Finset.sum_product,Finset.sum_mul_sum]
    _ ≤ 16 := by
      have h := mul_le_mul (geometric_four A) (geometric_four B)
        (Finset.sum_nonneg (fun _ _ => by positivity)) (by norm_num : (0:ℚ)≤4)
      norm_num at h
      exact h

/-- A uniform moment for a successor forest with distinct assigned children
and terminals of the form 2^u*z^k-1. The geometric terminal estimate
continues to hold when the number of terminals grows. -/
theorem successor_forest_dyadic_moment {z : ℕ} (zlo : 2≤z) (P L : Finset ℕ) (g : ℕ → ℕ)
    (pos : ∀ p ∈ P, 2<p) (sub : L ⊆ P)
    (shape : ∀ p ∈ L, ∃ u k : ℕ, p+1=2^(u+1)*z^k)
    (child : ∀ p ∈ P\L, g p ∈ P ∧ 2*(g p-1) ≤ p-1)
    (unique : Set.InjOn g (↑(P\L) : Set ℕ)) :
    (∑ p ∈ P,(3/4:ℚ)^(p-1).log2) ≤ 64 := by
  classical
  let f := fun p : ℕ => (3/4:ℚ)^(p-1).log2
  let S := P\L
  have lw : (∑ p ∈ L,f p)≤16 := terminal_dyadic_weight zlo _ (fun p hp => pos p (sub hp)) shape
  have point (p : ℕ) (hp : p ∈ S) : f p ≤ (3/4:ℚ)*f (g p) := by
    obtain ⟨gm,step⟩ := child p hp
    have cp := pos _ gm
    have pp := pos _ (Finset.mem_sdiff.mp hp).1
    have base := (Nat.le_log2 (by omega : g p-1≠0)).mp (le_refl (g p-1).log2)
    have high : 2^((g p-1).log2+1) ≤ p-1 := by
      rw [pow_succ]; omega
    dsimp [f]
    rw [← pow_succ']
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ((Nat.le_log2 (by omega : p-1≠0)).mpr high)
  have inside : S.image g ⊆ P := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact (child p hp).1
  have inn : (∑ p ∈ S, f p) ≤ (3/4:ℚ)*(∑ p ∈ P,f p) := calc
    _ ≤ ∑p ∈ S,(3/4:ℚ)*f (g p) := Finset.sum_le_sum point
    _ = (3/4:ℚ)*(∑ p ∈ S.image g, f p) := by
      rw [←Finset.mul_sum,Finset.sum_image unique]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg inside
      (fun p _ _ => by dsimp [f]; positivity)) (by norm_num)
  have sum : (∑ p ∈ S,f p)+(∑ p ∈ L,f p)=∑ p ∈ P,f p := Finset.sum_sdiff sub
  change (∑ p ∈ P,f p) ≤64
  linarith

private lemma terminal_count_in_band {z : ℕ} (zlo : 2≤z) (S : Finset ℕ) (j : ℕ)
    (pos : ∀ p ∈ S, 2<p) (cut : ∀ p ∈ S, p ≤ 2^(j+1))
    (form : ∀ p ∈ S, ∃ u k : ℕ, p+1=2^(u+1)*z^k) : S.card ≤ (j+1)^2 := by
  classical
  choose! u k sh using form
  let code := fun p : ℕ => (u p,k p)
  have inj : Set.InjOn code (S:Set ℕ) := by
    intro x hx y hy eq
    have a : u x=u y := congrArg Prod.fst eq
    have b : k x=k y := congrArg Prod.snd eq
    have e := sh x hx
    rw [a,b,← sh y hy] at e
    omega
  have map (p : ℕ) (hp : p ∈ S) : code p ∈ Finset.range (j+1) ×ˢ Finset.range (j+1) := by
    have pp := pos p hp
    have a : p+1=2*(2^(u p)*z^(k p)) := by rw [sh p hp,pow_succ]; ring
    have lo : 2^(u p+k p) ≤ p-1 := calc
      _ = 2^(u p)*2^(k p) := pow_add _ _ _
      _ ≤ 2^(u p)*z^(k p) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left zlo _)
      _ ≤ _ := by omega
    have lim := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      (lo.trans_lt (show p-1<2^(j+1) by have := cut p hp; omega))
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show u p<j+1 by omega),Finset.mem_range.mpr (show k p<j+1 by omega)⟩
  have card := Finset.card_le_card_of_injOn (s:=S) (t:=Finset.range (j+1) ×ˢ Finset.range (j+1)) code map inj
  simpa [pow_two] using card

/-- Only quadratically many ordinary primes can occur in a single dyadic
interval, independently of the size of the repeated prime or the number of leaves.
Nonterminal vertices below the upper endpoint inject below the lower endpoint. -/
theorem successor_forest_band_count {z : ℕ} (zlo : 2≤z) (P L : Finset ℕ) (g : ℕ → ℕ)
    (pos : ∀ p ∈ P, 2<p)
    (shape : ∀ p ∈ L, ∃ u k : ℕ, p+1=2^(u+1)*z^k)
    (child : ∀ p ∈ P\L, g p ∈ P ∧ 2*(g p-1) ≤ p-1)
    (unique : Set.InjOn g (↑(P\L) : Set ℕ)) (j : ℕ) :
    (P.filter (fun p => 2^j<p ∧ p≤2^(j+1))).card ≤ (j+1)^2 := by
  classical
  let A := P.filter (fun p => p ≤ 2^(j+1))
  let R := P.filter (fun p => p ≤ 2^j)
  let B := P.filter (fun p => 2^j<p ∧ p≤2^(j+1))
  let U := A.filter (fun p => p ∈ L)
  let V := A.filter (fun p => p ∉ L)
  have splitL : U.card+V.card=A.card := Finset.card_filter_add_card_filter_not (s:=A) (fun p => p∈L)
  have a : A.filter (fun p => p≤2^j) = R := by
    ext p
    have d : 2^j≤2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [A,R,Finset.mem_filter]
    constructor <;> rintro ⟨h,t⟩
    · exact ⟨h.1,t⟩
    · exact ⟨⟨h,t.trans d⟩,t⟩
  have b : A.filter (fun p => ¬p≤2^j) = B := by
    ext p
    simp [A,B,and_assoc,and_comm]
  have splitB := Finset.card_filter_add_card_filter_not (s:=A) (fun p => p≤2^j)
  rw [a,b] at splitB
  have lo := terminal_count_in_band zlo U j
    (fun p hp => pos p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
    (fun _ hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
    (fun p hp => shape p (Finset.mem_filter.mp hp).2)
  have sub (p : ℕ) (hp : p ∈ V) : p ∈ P\L := by
    obtain ⟨ha,nl⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp ha).1,nl⟩
  have map (p : ℕ) (hp : p ∈ V) : g p ∈ R := by
    obtain ⟨gp,l⟩ := child p (sub p hp)
    have cut := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have gpPos := pos _ gp
    have pPos := pos _ (Finset.mem_sdiff.mp (sub p hp)).1
    rw [pow_succ] at cut
    exact Finset.mem_filter.mpr ⟨gp,by omega⟩
  have card := Finset.card_le_card_of_injOn (s:=V) (t:=R) g map
    (fun x hx y hy e => unique (sub x hx) (sub y hy) e)
  change B.card ≤ _
  omega

/-- Quadratic counts in successive dyadic bands give the exact elementary
envelope coming from the tail of the arithmetico-geometric series. -/
theorem near_harmonic_bound_of_dyadic_counts (P : Finset ℕ)
    (band : ∀ j : ℕ, (P.filter (fun p => 2^j<p ∧ p≤2^(j+1))).card ≤ (j+1)^2) (J : ℕ) :
    (∑ p ∈ P.filter (fun p => 2^J<p), (1:ℚ)/p)
      ≤ (2*(J:ℚ)^2+8*J+12)/(2:ℚ)^J := by
  classical
  let T := fun j : ℕ => P.filter (fun p => 2^j<p)
  let B := fun j : ℕ => P.filter (fun p => 2^j<p ∧ p≤2^(j+1))
  let R := fun j : ℕ => (2*(j:ℚ)^2+8*j+12)/(2:ℚ)^j
  have step (j : ℕ) : (((j+1:ℕ):ℚ)^2)/(2:ℚ)^j+R (j+1)=R j := by
    dsimp [R]
    push_cast
    rw [pow_succ]
    field_simp
    ring
  have slice (j : ℕ) : (∑ p ∈ B j,(1:ℚ)/p) ≤ (((j+1:ℕ):ℚ)^2)/(2:ℚ)^j := calc
    _ ≤ ∑ _p ∈ B j,(1:ℚ)/(2:ℚ)^j := by
      apply Finset.sum_le_sum
      intro p hp
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (Finset.mem_filter.mp hp).2.1.le
    _ = ((B j).card:ℚ)/(2:ℚ)^j := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast band j
  have run (l j : ℕ) (cover : ∀ p ∈ P,p≤2^(j+l)) : (∑ p ∈ T j,(1:ℚ)/p) ≤ R j := by
    induction l generalizing j with
    | zero =>
      have emp : T j=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro p hp
        obtain ⟨pm,gt⟩ := Finset.mem_filter.mp hp
        have := cover p pm
        simp only [Nat.add_zero] at this
        omega)
      rw [emp,Finset.sum_empty]
      dsimp [R]
      positivity
    | succ l ih =>
      have next := ih (j+1) (by simpa only [show j+1+l=j+(l+1) by omega] using cover)
      have a : (T j).filter (fun p => p≤2^(j+1))=B j := by
        ext p; simp [T,B,and_assoc]
      have b : (T j).filter (fun p => ¬p≤2^(j+1))=T (j+1) := by
        ext p
        have up : 2^j ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
        simp only [T,Finset.mem_filter,not_le]
        constructor
        · rintro ⟨⟨pm,_⟩,gt⟩; exact ⟨pm,gt⟩
        · rintro ⟨pm,gt⟩; exact ⟨⟨pm,up.trans_lt gt⟩,gt⟩
      have sum := Finset.sum_filter_add_sum_filter_not (T j) (fun p => p≤2^(j+1)) (fun p => (1:ℚ)/p)
      rw [a,b] at sum
      rw [←sum,←step]
      exact add_le_add (slice _) next
  apply run (P.sup id)
  intro p hp
  have lo : p≤P.sup id := Finset.le_sup (f:=id) hp
  exact (lo.trans (show P.sup id≤J+P.sup id by omega)).trans (Nat.lt_pow_self (by decide : 1<2)).le

/-- At most cubically many simple primes can occur below a dyadic cutoff. -/
theorem cumulative_count_of_dyadic_counts (P : Finset ℕ) (pos : ∀ p ∈ P, 2<p)
    (band : ∀ j : ℕ, (P.filter (fun p => 2^j<p ∧ p≤2^(j+1))).card ≤ (j+1)^2) (J : ℕ) :
    (P.filter (fun p => p≤2^J)).card ≤ J^3 := by
  classical
  induction J with
  | zero =>
    have empty : P.filter (fun p => p≤2^0) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro p hp
      obtain ⟨pm,le⟩ := Finset.mem_filter.mp hp
      have := pos p pm
      norm_num at le
      omega)
    rw [empty]; simp
  | succ j ih =>
    let A := P.filter (fun p => p≤2^(j+1))
    have a : A.filter (fun p => p≤2^j)=P.filter (fun p => p≤2^j) := by
      ext p
      have up : 2^j≤2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [A,Finset.mem_filter]
      constructor
      · rintro ⟨⟨pm,_⟩,l⟩; exact ⟨pm,l⟩
      · rintro ⟨pm,l⟩; exact ⟨⟨pm,l.trans up⟩,l⟩
    have b : A.filter (fun p => ¬p≤2^j)=P.filter (fun p => 2^j<p ∧ p≤2^(j+1)) := by
      ext p; simp [A,and_assoc,and_comm]
    have spl := Finset.card_filter_add_card_filter_not (s:=A) (fun p => p≤2^j)
    rw [a,b] at spl
    change A.card ≤ _
    nlinarith [band j]

private lemma unique_repeated_forest_structure {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z) :
    let P := (n.primeFactors.erase 2).erase z
    ∃ (L : Finset ℕ) (g : ℕ → ℕ), (∀ p ∈ P,2<p) ∧ L ⊆ P ∧
      (∀ p ∈ L,∃ u k : ℕ,p+1=2^(u+1)*z^k) ∧
      (∀ p ∈ P\L,g p ∈ P ∧ 2*(g p-1)≤p-1) ∧ Set.InjOn g (↑(P\L):Set ℕ) := by
  classical
  have pr : Nat.Prime z := ((rep z).mpr rfl).1
  have z2 : z ≠ 2 := ((rep z).mpr rfl).2.1
  obtain ⟨zn,simple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' rep
  obtain ⟨hP,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨pr,zn,h.2.ne'⟩) z2 simple
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({z} : Finset ℕ))
  have hK : ∀ c : ℕ, c.Prime → c ∣ z^n.factorization z → c ∈ ({z} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc pr).mp (hc.dvd_of_dvd_pow hd))
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨close,_,one,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK E
  obtain ⟨g,hg⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_child ({z}:Finset ℕ)
  let L := P.filter (fun p => g p=1)
  have pos (p : ℕ) (hp : p ∈ P) : 2<p := by
    obtain ⟨pp,ne⟩ := hP p hp
    have := pp.two_le
    omega
  have leaf (p : ℕ) (hp : p ∈ L) : ∃ u k : ℕ,p+1=2^(u+1)*z^k := by
    obtain ⟨mem,terminal⟩ := Finset.mem_filter.mp hp
    obtain ⟨u,k,form⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_mul_pow_of_odd_primes_eq
      (M:=p+1) (z:=z) (by omega) (fun c cp c2 cd => Finset.mem_singleton.mp ((hg p).2.1 terminal c cp c2 cd))
    obtain ⟨pp,p2⟩ := hP p mem
    have po := pp.odd_of_ne_two p2
    have kp : u≠0 := by
      rintro rfl
      rw [pow_zero,one_mul] at form
      have a := Nat.odd_iff.mp po
      have b := Nat.odd_iff.mp ((pr.odd_of_ne_two z2).pow (n:=k))
      omega
    exact ⟨u-1,k,by rwa [show u-1+1=u by omega]⟩
  have nonleaf (p : ℕ) (hp : p ∈ P\L) : p ∈ P ∧ g p ≠ 1 := by
    obtain ⟨pm,ne⟩ := Finset.mem_sdiff.mp hp
    exact ⟨pm,fun e => ne (Finset.mem_filter.mpr ⟨pm,e⟩)⟩
  have child (p : ℕ) (hp : p ∈ P\L) : g p ∈ P ∧ 2*(g p-1)≤p-1 := by
    obtain ⟨pm,nl⟩ := nonleaf p hp
    obtain ⟨cp,c2,cz⟩ := (hg p).2.2.1 nl
    obtain ⟨pp,p2⟩ := hP p pm
    have bound := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le cp c2 pp p2 (hg p).1
    exact ⟨close _ cp c2 cz _ pm (hg p).1,by omega⟩
  have unique : Set.InjOn g (↑(P\L):Set ℕ) := by
    intro x hx y hy eq
    obtain ⟨xm,nl⟩ := nonleaf x hx
    obtain ⟨cp,c2,cz⟩ := (hg x).2.2.1 nl
    exact one (g x) cp c2 cz x xm y (nonleaf y hy).1 (hg x).1 (eq ▸ (hg y).1)
  have eq : (n.primeFactors.erase 2).erase z = P := by ext p; simp [P, and_comm, and_left_comm, and_assoc]
  dsimp only
  rw [eq]
  exact ⟨L,g,pos,Finset.filter_subset _ _,leaf,child,unique⟩

/-- The reciprocal mass of all large simple primes has uniform dyadic
decay when z is the only repeated odd prime. The injective child construction comes
from @adammcarter (#1834). Related reciprocal tails in @ubuwaits
(#23976) depend on the number of exceptional vertices. -/
theorem reciprocal_tail_of_unique_repeated {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z) (J : ℕ) :
    (∑ p ∈ ((n.primeFactors.erase 2).erase z).filter (fun p => 2^J<p), (1:ℚ)/p)
      ≤ 64*(2/3:ℚ)^J := by
  classical
  let P := (n.primeFactors.erase 2).erase z
  obtain ⟨L,g,pos,sub,leaf,child,unique⟩ := unique_repeated_forest_structure h rep
  have M := successor_forest_dyadic_moment ((rep z).mpr rfl).1.two_le P L g pos sub leaf child unique
  let S := P.filter (fun p => 2^J<p)
  let f := fun p : ℕ => (3/4:ℚ)^(p-1).log2
  have fs : (∑ p ∈ S,f p) ≤ 64 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun p _ _ => by dsimp [f]; positivity)).trans M
  have point (p : ℕ) (hp : p ∈ S) : (1:ℚ)/p ≤ (2/3:ℚ)^J * f p := by
    obtain ⟨pm,large⟩ := Finset.mem_filter.mp hp
    have pp := pos p pm
    let d := (p-1).log2
    have nz : p-1≠0 := by omega
    have low : 2^d ≤ p-1 := (Nat.le_log2 nz).mp (le_refl _)
    have jd : J≤d := (Nat.le_log2 nz).mpr (by omega)
    have inv : (1:ℚ)/p ≤ (1/2:ℚ)^d := by
      rw [div_pow,one_pow]
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast low.trans (Nat.sub_le _ _)
    have rhs : (1/2:ℚ)^d=(2/3:ℚ)^d*(3/4:ℚ)^d := by rw [←mul_pow]; norm_num
    rw [rhs] at inv
    exact inv.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) jd) (by positivity))
  calc
    _ ≤ ∑ p ∈ S,(2/3:ℚ)^J*f p := Finset.sum_le_sum point
    _ = (2/3:ℚ)^J*(∑ p ∈ S,f p) := (Finset.mul_sum ..).symm
    _ ≤ _ := by rw [mul_comm 64]; exact mul_le_mul_of_nonneg_left fs (by positivity)

/-- Every dyadic band contains at most (j+1)^2 ordinary primes. The
bound is uniform over all choices of the sole repeated odd prime. -/
theorem ordinary_primes_per_dyadic_band {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z) (j : ℕ) :
    (((n.primeFactors.erase 2).erase z).filter (fun p => 2^j<p ∧ p≤2^(j+1))).card ≤ (j+1)^2 := by
  obtain ⟨L,g,pos,_,shape,child,uniq⟩ := unique_repeated_forest_structure h rep
  exact successor_forest_band_count ((rep z).mpr rfl).1.two_le _ L g pos shape child uniq j

/-- The number of ordinary primes up to an arbitrary cutoff has cubic
growth in its binary logarithm. -/
theorem ordinary_count_below_of_unique_repeated {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z) (H : ℕ) :
    (((n.primeFactors.erase 2).erase z).filter (fun p => p≤H)).card ≤ (H.log2+1)^3 := by
  classical
  let P := (n.primeFactors.erase 2).erase z
  obtain ⟨_,_,pos,_,_,_,_⟩ := unique_repeated_forest_structure h rep
  have sub : P.filter (fun p => p≤H) ⊆ P.filter (fun p => p≤2^(H.log2+1)) := by
    intro p hp
    obtain ⟨pm,b⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨pm,b.trans (Nat.lt_log2_self (n:=H)).le⟩
  exact (Finset.card_le_card sub).trans (cumulative_count_of_dyadic_counts P pos
    (ordinary_primes_per_dyadic_band h rep) _)

/-- Explicit reciprocal tail at an arbitrary positive cutoff. -/
theorem reciprocal_tail_above_of_unique_repeated {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z) (H : ℕ) (Hp : 0<H) :
    (∑ p ∈ ((n.primeFactors.erase 2).erase z).filter (fun p => H<p),(1:ℚ)/p)
      ≤ (4*(H.log2:ℚ)^2+16*H.log2+24)/(H:ℚ) := by
  classical
  let P := (n.primeFactors.erase 2).erase z
  have sub : P.filter (fun p => H<p) ⊆ P.filter (fun p => 2^H.log2<p) := by
    intro p hp
    obtain ⟨pm,gt⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨pm,((Nat.le_log2 Hp.ne').mp (le_refl _)).trans_lt gt⟩
  have b := near_harmonic_bound_of_dyadic_counts P (ordinary_primes_per_dyadic_band h rep) H.log2
  apply (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (1:ℚ)/p) sub (fun _ _ _ => by positivity)).trans
  apply b.trans
  have hg := Nat.lt_log2_self (n:=H)
  rw [pow_succ] at hg
  have cmp : (H:ℚ) ≤ (2:ℚ)^H.log2*2 := by exact_mod_cast hg.le
  apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast Hp)).mpr
  have mul := mul_le_mul_of_nonneg_left cmp
    (by positivity : 0 ≤ 2*(H.log2:ℚ)^2+8*H.log2+12)
  nlinarith only [mul]

private lemma seventeen_bound_with_count {a e B C L : ℕ} (P : Finset ℕ) (v s : ℕ → ℕ)
    (balance : e ≤ a+1 + ∑ p ∈ P, v p) (prime : ∀ p ∈ P, p.Prime)
    (small : ∀ p ∈ P, p≤B → v p≤C) (num : (P.filter (fun p => p≤B)).card≤C)
    (seeds : ∀ p ∈ P, B < p → p ∣ 2^a+1 ∨ p ∣ 17^e+1)
    (high : ∀ p ∈ P, B < p → 0 < s p ∧ 2*s p ≤ 17^L ∧ p+1=2*s p*17^(v p))
    (mixed : (P.filter (fun p => B<p ∧ p+1 ≠ 2*17^(v p))).card ≤ C) :
    e ≤ 4*a+4+2*C^2+2*(C^2*L) := by
  classical
  let Small := P.filter (fun p => p ≤ B)
  let H := P.filter (fun p => ¬ p ≤ B)
  let A := H.filter (fun p => p ∣ 2^a+1)
  let R := H.filter (fun p => ¬ p ∣ 2^a+1)
  let J := R.filter (fun p => p+1=2*17^(v p))
  let M := R.filter (fun p => ¬ p+1=2*17^(v p))
  have csplit : (∑ p ∈ Small,v p)+(∑ p ∈ H,v p) = ∑ p ∈ P,v p :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have asplit : (∑ p ∈ A,v p)+(∑ p ∈ R,v p) = ∑ p ∈ H,v p :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have jsplit : (∑ p ∈ J,v p)+(∑ p ∈ M,v p) = ∑ p ∈ R,v p :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have sb : (∑ p ∈ Small,v p) ≤ C^2 := calc
    _ ≤ ∑ _p ∈ Small,C := Finset.sum_le_sum (fun p hp =>
      small p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
    _ = Small.card*C := by simp
    _ ≤ C^2 := by simpa only [pow_two] using Nat.mul_le_mul_right C num
  have ha (p : ℕ) (hp : p ∈ A) : p ∈ P ∧ B<p ∧ p ∣ 2^a+1 := by
    obtain ⟨hi,sd⟩ := Finset.mem_filter.mp hp
    obtain ⟨mem,gt⟩ := Finset.mem_filter.mp hi
    exact ⟨mem,by omega,sd⟩
  have subA : A ⊆ (2^a+1).primeFactors := by
    intro p hp
    obtain ⟨mem,_,sd⟩ := ha p hp
    exact Nat.mem_primeFactors.mpr ⟨prime p mem,sd,by positivity⟩
  have term := (Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q) subA).trans
    (Nat.prod_primeFactors_dvd (2^a+1))
  have big (p : ℕ) (hp : p ∈ A) : 17^(v p) ≤ p := by
    obtain ⟨mem,gt,_⟩ := ha p hp
    obtain ⟨pos,_,shape⟩ := high p mem gt
    have htwo := Nat.mul_le_mul_right (17^(v p)) (show 2 ≤ 2*s p by omega)
    have nonzero : 0 < 17^(v p) := by positivity
    omega
  have sa := two_seed_valuation_budget v big (Nat.le_of_dvd (by positivity) term)
  have hr (p : ℕ) (hp : p ∈ R) : p ∈ P ∧ B<p ∧ p ∣ 17^e+1 := by
    obtain ⟨hi,abs⟩ := Finset.mem_filter.mp hp
    obtain ⟨mem,gt⟩ := Finset.mem_filter.mp hi
    exact ⟨mem,by omega,(seeds p mem (by omega)).resolve_left abs⟩
  suffices e ≤ 2*(2*a)+4+2*C^2+2*(C^2*L) by omega
  apply seventeen_exponent_additive_of_balance (a := 2*a) J M v (by omega)
  · intro x hx y hy eq
    have a := (Finset.mem_filter.mp hx).2
    have b := (Finset.mem_filter.mp hy).2
    rw [eq] at a
    omega
  · intro p hp
    obtain ⟨mem,shape⟩ := Finset.mem_filter.mp hp
    exact pure_seventeen_root_square shape (hr p mem).2.2
  · apply (Finset.card_le_card (show M ⊆ P.filter (fun p => B<p ∧ p+1 ≠ 2*17^(v p)) by
      intro p hp
      obtain ⟨rm,ne⟩ := Finset.mem_filter.mp hp
      obtain ⟨pm,gt,_⟩ := hr p rm
      exact Finset.mem_filter.mpr ⟨pm,gt,ne⟩)).trans mixed
  · intro p hp
    obtain ⟨mem,gt,sd⟩ := hr p (Finset.mem_filter.mp hp).1
    obtain ⟨pos,cap,shape⟩ := high p mem gt
    exact seventeen_root_square_of_cap pos shape sd cap

private lemma successor_count_with_budget {P : Finset ℕ} {a e B C Z : ℕ}
    (hp : ∀ p ∈ P, 1 < p) (h2 : a = ∑ p ∈ P, (p+1).factorization 2)
    (h17 : ∑ p ∈ P, (p+1).factorization 17 ≤ e)
    (unit : ∀ p ∈ P, B < p → (p+1).factorization 2=1)
    (mixed : ((P.filter (fun p => B < p)).filter (fun p => p+1 ≠ 2*17^((p+1).factorization 17))).card ≤ C)
    (smallSum : (∑ p ∈ P.filter (fun p => ¬B<p), (p+1).factorization 2) ≤ Z)
    (t : ℕ) : a ≤ Z + C + t + e/(t+1) := by
  classical
  let d := fun p : ℕ => (p+1).factorization 2
  let k := fun p : ℕ => (p+1).factorization 17
  let X := P.filter (fun p => B < p)
  let S := P.filter (fun p => ¬ B < p)
  let Pure := fun p : ℕ => p+1 = 2*17^(k p)
  let Y := X.filter Pure
  let L := Y.filter (fun p => k p ≤ t)
  let H := Y.filter (fun p => ¬ k p ≤ t)
  have mass : a = X.card + ∑ p ∈ S, d p := by
    have hx : ∑ p ∈ X, d p = X.card := calc
      _ = ∑ _p ∈ X, 1 := Finset.sum_congr rfl (fun p h =>
        unit p (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2)
      _ = _ := by simp
    rw [h2,← hx]
    exact (Finset.sum_filter_add_sum_filter_not P (fun p => B < p) d).symm
  have small : ∑ p ∈ S, d p ≤ Z := smallSum
  have partition : Y.card+(X.filter (fun p => ¬ Pure p)).card = X.card :=
    Finset.card_filter_add_card_filter_not Pure
  have pSize : X.card ≤ Y.card + C := by
    change (X.filter (fun p => ¬ Pure p)).card ≤ C at mixed
    omega
  have pieces : L.card+H.card=Y.card := Finset.card_filter_add_card_filter_not (fun p => k p ≤ t)
  have low : L.card ≤ t := by
    have bound := Finset.card_le_card_of_injOn (s:=L) (t:=Finset.Icc 1 t) k (by
      intro p h
      obtain ⟨hy,le⟩ := Finset.mem_filter.mp h
      obtain ⟨hx,ep⟩ := Finset.mem_filter.mp hy
      have := hp p (Finset.mem_filter.mp hx).1
      have nz : k p ≠ 0 := by
        intro z
        change p+1 = 2*17^(k p) at ep
        rw [z] at ep
        simp at ep
        omega
      exact Finset.mem_Icc.mpr ⟨by omega,le⟩) (by
      intro p ph q qh eq
      have pe := (Finset.mem_filter.mp (Finset.mem_filter.mp ph).1).2
      have qe := (Finset.mem_filter.mp (Finset.mem_filter.mp qh).1).2
      change p+1=2*17^(k p) at pe
      change q+1=2*17^(k q) at qe
      rw [eq] at pe
      omega)
    simpa using bound
  have high : H.card ≤ e/(t+1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<t+1)).mpr
    calc H.card*(t+1) = ∑ _p ∈ H, (t+1) := by simp
         _ ≤ ∑ p ∈ H, k p := Finset.sum_le_sum (fun p h => by
           have := (Finset.mem_filter.mp h).2
           omega)
         _ ≤ ∑ p ∈ P, k p := Finset.sum_le_sum_of_subset (fun p h =>
           (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1)
         _ ≤ e := h17
  omega

private lemma successor_ordinary_support_bound {n p u B : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=17) (mem : p ∈ ordinaryPrimes n)
    (div : u ∣ p+1) (u2 : ¬2∣u) (u17 : ¬17∣u)
    (cap : ∀ q ∈ n.primeFactors, ¬q ∣ 2^(padicValNat 2 n)+1 →
      ¬q ∣ 17^(n.factorization 17)+1 → q≤B) :
    u ≤ B^((ordinaryPrimes n).filter (fun p => p≤B)).card := by
  classical
  obtain ⟨pp,p2,p17,pn⟩ := ordinary_mem mem
  have pm := Nat.mem_primeFactors.mpr ⟨pp,pn,h.2.ne'⟩
  obtain ⟨_,simple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' rep
  have term := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) pm
  rw [simple p pm p2 p17,pow_one,Nat.add_comm 1 p,OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at term
  have un := (Nat.odd_iff.mpr (by omega : u%2=1)).coprime_two_right.dvd_of_dvd_mul_left (div.trans term)
  have sq : Squarefree u := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro q qp qd
    rw [←pow_two] at qd
    have qu := (dvd_pow_self q (by decide : 2 ≠ 0)).trans qd
    have eq := (rep q).mp ⟨qp,fun e => u2 (e ▸ qu),qd.trans un⟩
    exact u17 (eq ▸ qu))
  let T := (ordinaryPrimes n).filter (fun q => q≤B)
  have sub : u.primeFactors ⊆ T := by
    intro q hq
    obtain ⟨qp,qu,_⟩ := Nat.mem_primeFactors.mp hq
    have q2 : q≠2 := fun e => u2 (e ▸ qu)
    have q17 : q≠17 := fun e => u17 (e ▸ qu)
    obtain ⟨qn,ban2,ban17,_⟩ := successor_sources h rep qp q2 q17 pp p2 p17 pn (qu.trans div)
    exact Finset.mem_filter.mpr ⟨ordinary_of_dvd h.2.ne' qp q2 q17 qn,
      cap _ (Nat.mem_primeFactors.mpr ⟨qp,qn,h.2.ne'⟩) ban2 ban17⟩
  have tl : 0<∏q ∈ T,q := Finset.prod_pos (fun q hq => (ordinary_mem (Finset.mem_filter.mp hq).1).1.pos)
  have pr := Nat.le_of_dvd tl (Finset.prod_dvd_prod_of_subset _ _ (fun q:ℕ=>q) sub)
  rw [Nat.prod_primeFactors_of_squarefree sq] at pr
  apply pr.trans
  simpa only [Finset.prod_const] using (Finset.prod_le_prod' (s:=T) (g:=fun _ => B)
    (fun q hq => (Finset.mem_filter.mp hq).2))

private lemma fifth_power_valuation_bound {a e X : ℕ} (x2 : 2≤X)
    (lower : ∀ t : ℕ, a≤X^4+X^3+t+e/(t+1))
    (upper : e≤4*a+4+2*(X^3)^2+2*((X^3)^2*(X^4+1))) :
    a ≤ 5*X^5 := by
  let t := X^5+3
  have use := Nat.mul_le_mul_right (t+1) (lower t)
  rw [Nat.add_mul] at use
  have trunc := Nat.div_mul_le_self e (t+1)
  have eq : a*(t+1)=a*X^5+4*a := by dsimp [t]; ring
  rw [eq] at use
  have ub : a*X^5 ≤ (X^4+X^3+t)*(t+1)+4+2*(X^3)^2+2*((X^3)^2*(X^4+1)) := by omega
  have poly : (X^4+X^3+t)*(t+1)+4+2*(X^3)^2+2*((X^3)^2*(X^4+1)) ≤ (5*X^5)*X^5 := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le x2
    dsimp [t]
    ring_nf
    omega
  exact (Nat.le_of_mul_le_mul_right (ub.trans poly) (by positivity : 0<X^5))

/-- In the even-exponent repeated-17 branch, a bound on primes outside
both seed terms bounds the binary exponent by a polynomial in the
binary logarithm of that bound. -/
theorem exponent_bound_polylog_of_outside_cap {n B : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17)
    (av : Even (padicValNat 2 n)) (ev : Even (n.factorization 17)) (b2 : 2 ≤ B)
    (cap : ∀ p ∈ n.primeFactors, ¬p ∣ 2^(padicValNat 2 n)+1 →
      ¬p ∣ 17^(n.factorization 17)+1 → p≤B) :
    padicValNat 2 n ≤ 5*(B.log2+1)^5 := by
  classical
  let X := B.log2+1
  let a := padicValNat 2 n
  let e := n.factorization 17
  let P := ordinaryPrimes n
  let v := fun p : ℕ => (p+1).factorization 17
  let s := fun p : ℕ => ordCompl[17] ((p+1)/2)
  have x2 : 2≤X := by
    have := (Nat.le_log2 (by omega : B≠0)).mpr (show 2^1≤B by omega)
    dsimp [X]; omega
  have num : (P.filter (fun p => p≤B)).card ≤ X^3 :=
    ordinary_count_below_of_unique_repeated h rep B
  have bd : B+1≤2^X := Nat.lt_log2_self
  have b17 : B≤17^X := (Nat.le_succ _).trans (bd.trans (Nat.pow_le_pow_left (by decide) X))
  have dv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h
  have ap := (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mp dv
  rw [Nat.factorization_def n Nat.prime_two] at ap
  have pr : Nat.Prime 17 := by decide
  have es := (pr.pow_dvd_iff_le_factorization h.2.ne').mp ((rep 17).mpr rfl).2.2
  have ep : 0<e := by dsimp [e]; omega
  obtain ⟨two,lo,hi⟩ := kernel_exponent_sums h rep (a:=a) (e:=e) rfl rfl ap ep
  have shape (p : ℕ) (hp : p ∈ P) (big : B<p) := large_ordinary_shape h rep rfl rfl av ev cap hp big
  have seeds (p : ℕ) (hp : p ∈ P) (big : B<p) : p ∣ 2^a+1 ∨ p ∣ 17^e+1 := by
    by_contra! neg
    obtain ⟨pp,_,_,pn⟩ := ordinary_mem hp
    exact big.not_ge (cap p (Nat.mem_primeFactors.mpr ⟨pp,pn,h.2.ne'⟩) neg.1 neg.2)
  let Mixed := P.filter (fun p => B<p ∧ p+1≠2*17^(v p))
  have mixed : Mixed.card≤X^3 := by
    have oc : (outsidePrimes n) ⊆ P.filter (fun p => p≤B) := by
      intro p hp
      obtain ⟨pm,n2,n17⟩ := Finset.mem_filter.mp hp
      obtain ⟨pp,_,_,pn⟩ := ordinary_mem pm
      exact Finset.mem_filter.mpr ⟨pm,cap p (Nat.mem_primeFactors.mpr ⟨pp,pn,h.2.ne'⟩) n2 n17⟩
    apply (le_trans _ ((Finset.card_le_card oc).trans num))
    apply count_supplied_orders h rep Mixed id
    intro p hp
    obtain ⟨pm,big,ne⟩ := Finset.mem_filter.mp hp
    obtain ⟨pp,p2,_,_⟩ := ordinary_mem pm
    have four := root_mod_four pp p2 av ev (seeds p pm big)
    obtain ⟨q,qm,edge⟩ := outside_child h rep pm four ne
    exact ⟨p,pm,q,qm,edge,rfl⟩
  have smallSum : ∑ p ∈ P.filter (fun p => ¬B<p), (p+1).factorization 2 ≤ X^4 := calc
    _ ≤ ∑ _p ∈ P.filter (fun p => ¬B<p), X := Finset.sum_le_sum (fun p hp => by
      have b := (Finset.mem_filter.mp hp).2
      apply Nat.factorization_le_of_le_pow
      exact (show p+1≤B+1 by omega).trans bd)
    _ = (P.filter (fun p => p≤B)).card*X := by simp
    _ ≤ X^4 := by simpa only [pow_succ X 3] using Nat.mul_le_mul_right X num
  have small (p : ℕ) (_ : p∈P) (pb : p≤B) : v p ≤ X^3 := by
    have x3 : X ≤ X^3 := Nat.le_self_pow (by decide) X
    apply le_trans _ x3
    apply Nat.factorization_le_of_le_pow
    exact (Nat.succ_le_succ pb).trans (bd.trans (Nat.pow_le_pow_left (by decide) X))
  have high (p : ℕ) (hp : p∈P) (big : B<p) :
      0<s p ∧ 2*s p≤17^(X^4+1) ∧ p+1=2*s p*17^(v p) := by
    obtain ⟨_,sp,_,sh,sd,s2,s17⟩ := shape p hp big
    have odd := Nat.odd_iff.mp ((ordinary_mem hp).1.odd_of_ne_two (ordinary_mem hp).2.1)
    have sd' : s p ∣ p+1 := sd.trans (Nat.div_dvd_of_dvd (by omega : 2 ∣ p+1))
    have b := successor_ordinary_support_bound h rep hp sd' s2 s17 cap
    have ub : s p≤17^(X^4) := calc
      _ ≤ B^((P.filter (fun p => p≤B)).card) := b
      _ ≤ B^(X^3) := Nat.pow_le_pow_right (by omega) num
      _ ≤ (17^X)^(X^3) := Nat.pow_le_pow_left b17 _
      _ = _ := by rw [←pow_mul]; congr 1; ring
    have twice : 2*s p≤17^(X^4+1) := by
      rw [pow_succ,Nat.mul_comm _ 17]
      exact Nat.mul_le_mul (by decide) ub
    exact ⟨sp,twice,sh⟩
  have upper := seventeen_bound_with_count P v s hi (fun p hp => (ordinary_mem hp).1)
    small num seeds high mixed
  apply fifth_power_valuation_bound x2 _ upper
  intro t
  apply successor_count_with_budget (B:=B) (P:=P) (fun p hp => (ordinary_mem hp).1.one_lt)
    two lo (fun p hp big => (shape p hp big).1) _ smallSum t
  simpa only [Finset.filter_filter] using mixed


/-- A cap on the outside prime count and on the number of divisors of
the odd part of the binary exponent suffices for finiteness. -/
theorem bounded_of_outside_count_and_binary_divisors (K D : ℕ) :
    ∃ N : ℕ, ∀ {n i m : ℕ}, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=17) →
    Even (padicValNat 2 n) → Even (n.factorization 17) →
    padicValNat 2 n=2^i*m → Odd m → m.divisors.card≤D →
    (outsidePrimes n).card≤K → n≤N := by
  classical
  obtain ⟨U,bound⟩ := bounded_balanced_weight_classes (K+D+2^(K+1)+2) (2*K+2)
  refine ⟨U.factorial,?_⟩
  intro n i m h rep av ev ae mo md ext
  let e := n.factorization 17
  let a := padicValNat 2 n
  let P := ordinaryPrimes n
  let W := insert (2^a) (insert (17^e) P)
  have ep := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 17) h.2.ne').mp ((rep 17).mpr rfl).2.2
  obtain ⟨t,w,wo,ee⟩ := Nat.exists_eq_two_pow_mul_odd (by dsimp [e]; omega : e≠0)
  let A := m.divisors.image (fun d => 2^(i+1)*d)
  let E := w.divisors.image (fun d => 2^(t+1)*d)
  let H := insert (2^a) (insert (17^e) ((outsidePrimes n ∪ A) ∪ E))
  have count := exponent_seventeen_prime_powers h rep ev ee wo
  have Ec : E.card ≤ 2^(K+1) := Finset.card_image_le.trans ((divisors_card_le_two_pow_prime_powers w).trans
    (Nat.pow_le_pow_right (by decide) (count.trans (by omega))))
  have Ac : A.card ≤ D := Finset.card_image_le.trans md
  have Hc : H.card ≤ K+D+2^(K+1)+2 := by
    have t1 := Finset.card_union_le (outsidePrimes n) A
    have t2 := Finset.card_union_le (outsidePrimes n ∪ A) E
    have t3 := Finset.card_insert_le (17^e) ((outsidePrimes n ∪ A) ∪ E)
    have t4 := Finset.card_insert_le (2^a) (insert (17^e) ((outsidePrimes n ∪ A) ∪ E))
    change (insert (2^a) (insert (17^e) ((outsidePrimes n ∪ A) ∪ E))).card ≤ _
    omega
  have select (x : ℕ) (hx : x ∈ W) : ∃ l ∈ H, l ≤ x ∧ x ≤ 17^l := by
    have self (hh : x ∈ H) : ∃ l ∈ H, l ≤ x ∧ x ≤ 17^l :=
      ⟨x,hh,le_rfl,(Nat.lt_pow_self (by decide : 1<17)).le⟩
    rcases Finset.mem_insert.mp hx with hx | rest
    · exact self (hx ▸ Finset.mem_insert_self _ _)
    rcases Finset.mem_insert.mp rest with hx | hp
    · exact self (hx ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨xp,x2,_,_⟩ := ordinary_mem hp
    have lift (l : ℕ) (hl : l ∈ (outsidePrimes n ∪ A) ∪ E) : l ∈ H :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hl)
    by_cases root : x ∣ 2^a+1
    · obtain ⟨d,hm,_,_,lt,up⟩ := root_order_class (b:=2) (t:=i) (by decide) mo xp x2 (ae ▸ root)
      refine ⟨_,lift _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d,hm,rfl⟩))),lt.le,?_⟩
      exact up.trans (Nat.pow_le_pow_left (by decide) _)
    by_cases root' : x ∣ 17^e+1
    · obtain ⟨d,hm,_,_,lt,up⟩ := root_order_class (b:=17) (t:=t) (by decide) wo xp x2 (ee ▸ root')
      exact ⟨_,lift _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d,hm,rfl⟩)),lt.le,up⟩
    exact self (lift _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,root,root'⟩))))
  choose! L memL leL upL using select
  have lc : (W.image L).card ≤ K+D+2^(K+1)+2 :=
    (Finset.card_le_card (Finset.image_subset_iff.mpr memL)).trans Hc
  have exc := ordinary_exception_count h rep av ev
  let rare := fun p : ℕ => ¬∃ k : ℕ, p+1=2*17^k
  have sub : W.filter rare ⊆ insert (2^a) (insert (17^e) (P.filter rare)) := by
    intro x hx
    obtain ⟨mem,rx⟩ := Finset.mem_filter.mp hx
    rcases Finset.mem_insert.mp mem with eq | rest
    · exact eq ▸ Finset.mem_insert_self _ _
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_insert.mp rest with eq | old
    · exact eq ▸ Finset.mem_insert_self _ _
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨old,rx⟩)
  have rareCount : (W.filter rare).card ≤ 2*K+2 := by
    have a1 := Finset.card_le_card sub
    have a2 := Finset.card_insert_le (2^a) (insert (17^e) (P.filter rare))
    have a3 := Finset.card_insert_le (17^e) (P.filter rare)
    change (P.filter rare).card ≤ _ at exc
    omega
  obtain ⟨pos,bal,prod⟩ := balance_weights h rep
  have bounded := bound W L pos bal lc rareCount (fun x hx y hy same =>
    (upL y hy).trans (Nat.pow_le_pow_right (by decide : 0<17) (same ▸ leL x hx)))
  have subs : W ⊆ Finset.Ico 1 (U+1) := fun q hq => Finset.mem_Ico.mpr ⟨pos q hq,Nat.lt_succ_of_le (bounded q hq)⟩
  have v := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) subs
  rw [Finset.prod_Ico_id_eq_factorial] at v
  change (∏q ∈ W,q)=n at prod
  rw [prod] at v
  exact Nat.le_of_dvd (Nat.factorial_pos _) v

/-- For fixed K the even-exponent repeated-17 family has only finitely many
members with at most K ordinary prime factors outside both divisor sums. -/
theorem bounded_n_of_outside_count (K : ℕ) : ∃ N : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17) →
    Even (padicValNat 2 n) → Even (n.factorization 17) → (((n.primeFactors.erase 2).erase 17).filter (fun p =>
      ¬p ∣ 2^(padicValNat 2 n)+1 ∧ ¬p ∣ 17^(n.factorization 17)+1)).card ≤ K → n≤N := by
  obtain ⟨N,bound⟩ := bounded_of_outside_count_and_binary_divisors K (2^(2*K))
  refine ⟨N,?_⟩
  intro n h rep av ev ext
  change (outsidePrimes n).card ≤ K at ext
  have two := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h
  have aPos := (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mp two
  rw [Nat.factorization_def n Nat.prime_two] at aPos
  obtain ⟨i,m,mo,ea⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : padicValNat 2 n ≠ 0)
  have hi : 0 < i := by
    by_contra! nonpos
    rw [show i=0 by omega,pow_zero,one_mul] at ea
    exact (Nat.not_even_iff_odd.mpr mo) (ea ▸ av)
  have powers := exponent_two_prime_powers h rep hi ea mo
  exact bound h rep av ev ea mo ((divisors_card_le_two_pow_prime_powers m).trans
    (Nat.pow_le_pow_right (by decide) (powers.trans (by omega)))) ext

/-- In this family the finiteness question is equivalent to bounding the
number of outside primes. The primes themselves may have arbitrary size. -/
theorem finite_even_repeated_seventeen_iff_outside_count :
    let family : Set ℕ := {n | Erdos1052.IsUnitaryPerfect n ∧
      (∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=17) ∧ Even (padicValNat 2 n) ∧ Even (n.factorization 17)}
    family.Finite ↔ ∃ K : ℕ, ∀ n ∈ family,
    (((n.primeFactors.erase 2).erase 17).filter (fun p =>
      ¬p ∣ 2^(padicValNat 2 n)+1 ∧ ¬p ∣ 17^(n.factorization 17)+1)).card ≤ K := by
  change _ ↔ ∃ K : ℕ, ∀ n ∈ _, (outsidePrimes n).card ≤ K
  constructor
  · intro finite
    obtain ⟨K,bound⟩ := (finite.image (fun n => (outsidePrimes n).card)).bddAbove
    exact ⟨K,fun n hn => bound ⟨n,hn,rfl⟩⟩
  · rintro ⟨K,bound⟩
    obtain ⟨N,upper⟩ := bounded_n_of_outside_count K
    apply (Set.finite_Iic N).subset
    intro n hn
    exact upper n hn.1 hn.2.1 hn.2.2.1 hn.2.2.2 (bound n hn)

private lemma filtered_reciprocal_insert (S : Finset ℕ) (x J : ℕ) :
    (∑ p ∈ (insert x S).filter (fun p => 2^J<p),1/((p:ℚ)+1)) ≤
    (2/3:ℚ)^J + ∑ p ∈ S.filter (fun p => 2^J<p),1/((p:ℚ)+1) := by
  classical
  by_cases hx : x∈S
  · rw [Finset.insert_eq_of_mem hx]
    linarith [show 0≤(2/3:ℚ)^J by positivity]
  by_cases high : 2^J<x
  · rw [Finset.filter_insert,if_pos high,Finset.sum_insert (fun k => hx (Finset.mem_filter.mp k).1)]
    apply add_le_add_left
    calc
      1/((x:ℚ)+1) ≤ 1/(2:ℚ)^J := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (show 2^J≤x+1 by omega)
      _ = (1/2:ℚ)^J := by rw [div_pow,one_pow]
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · rw [Finset.filter_insert,if_neg high]
    linarith [show 0≤(2/3:ℚ)^J by positivity]

private lemma uniform_next_weight :
    ∃ G : ℕ → ℕ, ∀ {n z : ℕ}, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) →
      let W := insert (2^(padicValNat 2 n)) (insert (z^(n.factorization z)) ((n.primeFactors.erase 2).erase z))
      ∀ K : ℕ, (∃ w ∈ W, K<w) → ∃ x ∈ W, K<x ∧ x≤G K := by
  classical
  have small (K : ℕ) : ∃ j : ℕ, (2/3:ℚ)^j < 1/(132*(K.factorial:ℚ)) :=
    exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  choose J tiny using small
  let G := fun K : ℕ => 2^(J K)
  refine ⟨G,?_⟩
  intro n z h rep
  let X := 2^(padicValNat 2 n)
  let Y := z^(n.factorization z)
  let P := (n.primeFactors.erase 2).erase z
  let W := insert X (insert Y P)
  obtain ⟨pos,bal,eq⟩ := general_balance_weights h rep
  have tail (K : ℕ) : (2*(K.factorial:ℚ))*(∑ w ∈ W.filter (fun w => G K<w),1/((w:ℚ)+1))<1 := by
    have v := reciprocal_tail_of_unique_repeated h rep (J K)
    have sp : (∑ p ∈ P.filter (fun p => G K<p),1/((p:ℚ)+1)) ≤ 64*(2/3:ℚ)^(J K) := by
      apply le_trans _ v
      apply Finset.sum_le_sum
      intro p hp
      have pp := (Nat.prime_of_mem_primeFactors ((Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2).2))
      apply one_div_le_one_div_of_le (by exact_mod_cast pp.pos)
      linarith
    have x := filtered_reciprocal_insert (insert Y P) X (J K)
    have y := filtered_reciprocal_insert P Y (J K)
    have total : (∑ w ∈ W.filter (fun w => G K<w),1/((w:ℚ)+1)) ≤ 66*(2/3:ℚ)^(J K) := by
      dsimp only [W,G] at *
      linarith only [x,y,sp]
    have e := (lt_div_iff₀ (by positivity : (0:ℚ)<132*(K.factorial:ℚ))).mp (tiny K)
    have fac : (0:ℚ)<K.factorial := by exact_mod_cast Nat.factorial_pos K
    nlinarith only [mul_le_mul_of_nonneg_left total (show (0:ℚ)≤2*K.factorial by positivity),e]
  exact next_weight_from_small_tail G pos bal tail

private lemma separated_prefix (k start : ℕ) (F G : ℕ → ℕ) (mono : Monotone F) :
    ∃ X : ℕ, start≤X ∧ ∀ (W : Finset ℕ),
      (∀ K : ℕ, (∃ w ∈ W, K<w) → ∃ x ∈ W, K<x ∧ x≤G K) →
      (∃ w∈W, X<w) → ∃ T ⊆ W, k≤T.card ∧
      (∀ x∈T, start<x ∧ x≤X) ∧ (∀ x∈T, ∀ y∈T, x<y → F x<y) := by
  classical
  induction k with
  | zero =>
    exact ⟨start,le_rfl,fun _ _ _ => ⟨∅,Finset.empty_subset _,by simp,by simp,by simp⟩⟩
  | succ k ih =>
    obtain ⟨X,sx,prev⟩ := ih
    let H := max X (F X)
    let Y := max H (G H)
    have xh : X≤H := le_max_left .. 
    have hy : H≤Y := le_max_left ..
    refine ⟨Y,sx.trans (xh.trans hy),?_⟩
    rintro W gap ⟨w,hw,big⟩
    obtain ⟨T,sub,num,bounds,sep⟩ := prev W gap ⟨w,hw,(xh.trans hy).trans_lt big⟩
    obtain ⟨q,qw,hq,qb⟩ := gap H ⟨w,hw,hy.trans_lt big⟩
    have xq := xh.trans_lt hq
    have qt : q∉T := fun z => (not_le_of_gt xq) (bounds q z).2
    refine ⟨insert q T,Finset.insert_subset qw sub,by simpa [Finset.card_insert_of_notMem qt] using num,?_,?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | vt
      · exact ⟨sx.trans_lt xq,qb.trans (le_max_right ..)⟩
      · exact ⟨(bounds v vt).1,(bounds v vt).2.trans (xh.trans hy)⟩
    · intro a ha b hb ab
      rcases Finset.mem_insert.mp ha with rfl | at'
      · rcases Finset.mem_insert.mp hb with rfl | bt
        · omega
        · have := (bounds b bt).2
          omega
      · rcases Finset.mem_insert.mp hb with rfl | bt
        · exact ((mono (bounds a at').2).trans (le_max_right X (F X))).trans_lt hq
        · exact sep a at' b bt ab

/-- Uniformly in the repeated odd prime, arbitrarily large candidates must
already contain any prescribed number of widely separated simple odd primes
below a common finite cutoff. -/
theorem separated_simple_primes_below (k start : ℕ) (F : ℕ → ℕ) (mono : Monotone F) :
    ∃ X U : ℕ, ∀ {n z : ℕ}, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=z) → U<n →
      ∃ T ⊆ (n.primeFactors.erase 2).erase z, k≤T.card ∧
        (∀ p∈T, start<p ∧ p≤X) ∧ (∀ p∈T, ∀ q∈T, p<q → F p<q) := by
  classical
  obtain ⟨G,gap⟩ := uniform_next_weight
  obtain ⟨X,_,witnesses⟩ := separated_prefix (k+2) start F G mono
  refine ⟨X,X.factorial,?_⟩
  intro n z h rep big
  let A := 2^(padicValNat 2 n)
  let B := z^(n.factorization z)
  let P := (n.primeFactors.erase 2).erase z
  let W := insert A (insert B P)
  obtain ⟨pos,_,prod⟩ := general_balance_weights h rep
  have large : ∃ w∈W, X<w := by
    by_contra! small
    have sub : W ⊆ Finset.Ico 1 (X+1) := fun w hw => Finset.mem_Ico.mpr ⟨pos w hw,Nat.lt_succ_of_le (small w hw)⟩
    have dv := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) sub
    rw [Finset.prod_Ico_id_eq_factorial] at dv
    change (∏ w ∈ W,w)=n at prod
    rw [prod] at dv
    exact (not_le_of_gt big) (Nat.le_of_dvd (Nat.factorial_pos _) dv)
  obtain ⟨T,tw,tc,bounds,sep⟩ := witnesses W (gap h rep) large
  let S := (T.erase A).erase B
  have st : S ⊆ T := fun p hp => (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
  have sp : S ⊆ P := by
    intro p hp
    obtain ⟨pb,ha⟩ := Finset.mem_erase.mp hp
    obtain ⟨pa,ht⟩ := Finset.mem_erase.mp ha
    exact ((Finset.mem_insert.mp ((Finset.mem_insert.mp (tw ht)).resolve_left pa)).resolve_left pb)
  have cardA := Finset.pred_card_le_card_erase (s:=T) (a:=A)
  have cardB := Finset.pred_card_le_card_erase (s:=T.erase A) (a:=B)
  refine ⟨S,sp,?_,fun p hp => bounds p (st hp),fun p hp q hq => sep p (st hp) q (st hq)⟩
  dsimp only [S] at *
  omega

private lemma separated_card_le_cover {T A : Finset ℕ} {F : ℕ → ℕ} (mono : Monotone F)
    (sep : ∀ x∈T, ∀ y∈T, x<y → F x<y)
    (cover : ∀ x∈T, ∃ b∈A, b≤x ∧ x≤F b) : T.card≤A.card := by
  classical
  choose! L memL low up using cover
  apply Finset.card_le_card_of_injOn L memL
  intro x hx y hy eq
  rcases lt_trichotomy x y with xy | same | yx
  · exact False.elim ((not_le_of_gt (sep x hx y hy xy)) ((up y hy).trans (mono (eq ▸ low x hx))))
  · exact same
  · exact False.elim ((not_le_of_gt (sep y hy x hx yx)) ((up x hx).trans (mono (eq.symm ▸ low y hy))))

/-- Boundedly many arbitrarily placed size intervals [b,F(b)] can cover
all the simple odd prime divisors of only finitely many such candidates. -/
theorem bounded_of_prime_intervals (k : ℕ) (F : ℕ → ℕ) (mono : Monotone F) :
    ∃ U : ℕ, ∀ {n z : ℕ}, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=z) →
      (∃ A : Finset ℕ, A.card≤k ∧ ∀ p ∈ (n.primeFactors.erase 2).erase z,
        ∃ b ∈ A, b≤p ∧ p≤F b) → n≤U := by
  obtain ⟨_,U,large⟩ := separated_simple_primes_below (k+1) 0 F mono
  refine ⟨U,?_⟩
  rintro n z h rep ⟨A,small,cover⟩
  by_contra! big
  obtain ⟨T,sub,count,_,sep⟩ := large h rep big
  have := separated_card_le_cover mono sep (fun p hp => cover p (sub hp))
  omega

private lemma count_small_divisors (w b X : ℕ) :
    (w.divisors.filter (fun d => b*d≤X)).card ≤
      2^(w.divisors.filter (fun M => IsPrimePow M ∧ b*M≤X)).card := by
  classical
  let T := w.divisors.filter (fun M => IsPrimePow M ∧ b*M≤X)
  let S := w.divisors.filter (fun d => b*d≤X)
  let F := fun x : ℕ => T.filter (fun M => M∣x)
  have reconstruct (x y : ℕ) (hx : x∈S) (same : F x ⊆ F y) : x∣y := by
    obtain ⟨xw,small⟩ := Finset.mem_filter.mp hx
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k pp pk
    cases k with
    | zero => simp
    | succ j =>
      have power := (isPrimePow_nat_iff _).mpr ⟨p,j+1,pp,Nat.succ_pos _,rfl⟩
      have dw := Nat.mem_divisors.mpr ⟨pk.trans (Nat.mem_divisors.mp xw).1,(Nat.mem_divisors.mp xw).2⟩
      have cut := (Nat.mul_le_mul_left b (Nat.le_of_dvd (Nat.pos_of_mem_divisors xw) pk)).trans small
      exact (Finset.mem_filter.mp (same (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨dw,power,cut⟩,pk⟩))).2
  have count := Finset.card_le_card_of_injOn (s:=S) (t:=T.powerset) F
    (fun _ _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _))
    (fun x hx y hy e => Nat.dvd_antisymm (reconstruct x y hx e.le) (reconstruct y x hy e.ge))
  simpa [S,T] using count

/-- All sufficiently large candidates on the even repeated-17 branch already
have more than K outside primes below a common finite bound B. -/
theorem many_outside_primes_below (K : ℕ) :
    ∃ B U : ℕ, ∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) → Even (padicValNat 2 n) → Even (n.factorization 17) →
      U<n → K<(((n.primeFactors.erase 2).erase 17).filter (fun p =>
        (¬p∣2^(padicValNat 2 n)+1 ∧ ¬p∣17^(n.factorization 17)+1) ∧ p≤B)).card := by
  classical
  let D := K+2^(2*K)+2^K
  have mono : Monotone (fun x : ℕ => (17:ℕ)^x) := fun _ _ le => Nat.pow_le_pow_right (by decide) le
  obtain ⟨X,U,supply⟩ := separated_simple_primes_below (D+1) 0 _ mono
  refine ⟨17^X+2,U,?_⟩
  intro n h rep av ev big
  rw [← Finset.filter_filter]
  change K < ((outsidePrimes n).filter (fun p => p≤17^X+2)).card
  by_contra! cap
  let L := (outsidePrimes n).filter (fun p => p≤17^X+2)
  let a := padicValNat 2 n
  let e := n.factorization 17
  have ad := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h
  have ap := (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mp ad
  rw [Nat.factorization_def n Nat.prime_two] at ap
  have ep := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 17) h.2.ne').mp ((rep 17).mpr rfl).2.2
  obtain ⟨i,m,mo,ea⟩ := Nat.exists_eq_two_pow_mul_odd (by dsimp [a]; omega : a≠0)
  obtain ⟨t,w,wo,ee⟩ := Nat.exists_eq_two_pow_mul_odd (by dsimp [e]; omega : e≠0)
  have hi : 0 < i := by
    by_contra! bad
    rw [show i=0 by omega,pow_zero,one_mul] at ea
    exact (Nat.not_even_iff_odd.mpr mo) (ea ▸ av)
  have bm := (local_binary_prime_power_budget (X:=X) h rep hi ea mo).trans (Nat.mul_le_mul_left 2 cap)
  have ew := (local_seventeen_prime_powers (X:=X) h rep ev ee wo).trans cap
  let A := (m.divisors.filter (fun d => 2^i*d≤X)).image (fun d => 2^(i+1)*d)
  let E := (w.divisors.filter (fun d => 2^t*d≤X)).image (fun d => 2^(t+1)*d)
  have ac : A.card ≤ 2^(2*K) := Finset.card_image_le.trans ((count_small_divisors ..).trans
    (Nat.pow_le_pow_right (by decide) bm))
  have ec : E.card ≤ 2^K := Finset.card_image_le.trans ((count_small_divisors ..).trans
    (Nat.pow_le_pow_right (by decide) ew))
  obtain ⟨T,sub,count,cut,sep⟩ := supply h rep big
  have cover (p : ℕ) (hp : p∈T) : ∃ b∈(L∪A)∪E, b≤p ∧ p≤17^b := by
    have pm := sub hp
    obtain ⟨pp,p2,_,_⟩ := ordinary_mem pm
    have small := (cut p hp).2
    by_cases bin : p∣2^a+1
    · obtain ⟨d,hd,_,_,low,up⟩ := root_order_class (b:=2) (t:=i) (by decide) mo pp p2 (ea ▸ bin)
      have sz := (Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ i))).trans (low.le.trans small)
      exact ⟨_,Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,sz⟩,rfl⟩)),
        low.le,up.trans (Nat.pow_le_pow_left (by decide) _)⟩
    by_cases fer : p∣17^e+1
    · obtain ⟨d,hd,_,_,low,up⟩ := root_order_class (b:=17) (t:=t) (by decide) wo pp p2 (ee ▸ fer)
      have sz := (Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ t))).trans (low.le.trans small)
      exact ⟨_,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,sz⟩,rfl⟩),low.le,up⟩
    have xp : X<17^X := Nat.lt_pow_self (by decide : 1<17)
    have pl : p∈L := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨pm,bin,fer⟩,by omega⟩
    exact ⟨p,Finset.mem_union_left _ (Finset.mem_union_left _ pl),le_rfl,(Nat.lt_pow_self (by decide : 1<17)).le⟩
  have tc := separated_card_le_cover mono sep cover
  have union : ((L∪A)∪E).card ≤ D := (Finset.card_union_le ..).trans (Nat.add_le_add
    ((Finset.card_union_le ..).trans (Nat.add_le_add cap ac)) ec)
  omega

/-- Uniformly in n, every sufficiently large candidate in this family has
many outside primes that are widely separated and all lie below a fixed
cutoff. The separation rule can grow arbitrarily rapidly. -/
theorem separated_outside_primes_below (k start : ℕ) (F : ℕ → ℕ) (mono : Monotone F) :
    ∃ X U : ℕ, ∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) → Even (padicValNat 2 n) → Even (n.factorization 17) →
      U<n → ∃ T ⊆ ((n.primeFactors.erase 2).erase 17).filter (fun p =>
        ¬p∣2^(padicValNat 2 n)+1 ∧ ¬p∣17^(n.factorization 17)+1),
        k≤T.card ∧ (∀ p∈T, start<p ∧ p≤X) ∧ (∀ p∈T, ∀ q∈T, p<q → F p<q) := by
  classical
  have rule (H : ℕ) : ∃ B U : ℕ, ∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) → Even (padicValNat 2 n) → Even (n.factorization 17) →
      U<n → ∃ p∈outsidePrimes n, H<p ∧ p≤B := by
    obtain ⟨B,U,more⟩ := many_outside_primes_below (H+1)
    refine ⟨B,U,?_⟩
    intro n h rep av ev big
    have num := more h rep av ev big
    rw [← Finset.filter_filter] at num
    change H+1 < ((outsidePrimes n).filter (fun p => p≤B)).card at num
    by_contra! missing
    have sub : (outsidePrimes n).filter (fun p => p≤B) ⊆ Finset.range (H+1) := by
      intro p hp
      obtain ⟨pm,pb⟩ := Finset.mem_filter.mp hp
      have no := missing p pm
      exact Finset.mem_range.mpr (by omega)
    have le := Finset.card_le_card sub
    rw [Finset.card_range] at le
    omega
  choose B U next using rule
  let G := fun H => max (B H) (U H)
  obtain ⟨X,_,witnesses⟩ := separated_prefix k start F G mono
  refine ⟨X,U X,?_⟩
  intro n h rep av ev large
  obtain ⟨w,hw,lo,_⟩ := next X h rep av ev large
  apply witnesses (outsidePrimes n) _ ⟨w,hw,lo⟩
  rintro H ⟨q,hq,hlo⟩
  by_cases big : U H<n
  · obtain ⟨p,hp,lb,ub⟩ := next H h rep av ev big
    exact ⟨p,hp,lb,ub.trans (le_max_left ..)⟩
  · have pn := (ordinary_mem (Finset.mem_filter.mp hq).1).2.2.2
    exact ⟨q,hq,hlo,((Nat.le_of_dvd h.2 pn).trans (by omega : n≤U H)).trans (le_max_right ..)⟩

/-- For every fixed family of allowed interval shapes [b,F(b)], a bounded
number of such intervals can cover the outside primes of only finitely many
members of the even repeated-17 family. The endpoints may depend on n. -/
theorem bounded_of_outside_intervals (k : ℕ) (F : ℕ → ℕ) (mono : Monotone F) :
    ∃ U : ℕ, ∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) → Even (padicValNat 2 n) → Even (n.factorization 17) →
      (∃ A : Finset ℕ, A.card≤k ∧ ∀ p ∈ ((n.primeFactors.erase 2).erase 17).filter (fun p =>
        ¬p∣2^(padicValNat 2 n)+1 ∧ ¬p∣17^(n.factorization 17)+1),
        ∃ b∈A, b≤p ∧ p≤F b) → n≤U := by
  obtain ⟨_,U,large⟩ := separated_outside_primes_below (k+1) 0 F mono
  refine ⟨U,?_⟩
  rintro n h rep av ev ⟨A,small,cover⟩
  by_contra! big
  obtain ⟨T,sub,count,_,sep⟩ := large h rep av ev big
  have := separated_card_le_cover mono sep (fun p hp => cover p (sub hp))
  omega

private lemma dyPrime_12289 : Nat.Prime 12289 := by
  apply compressed_certificate (g:=11) [(2,12),(3,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl <;> norm_num

private lemma dyPrime_17903 : Nat.Prime 17903 := by
  apply compressed_certificate (g:=5) [(2,1),(8951,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl <;> norm_num

private lemma dyPrime_19207 : Nat.Prime 19207 := by
  apply compressed_certificate (g:=5) [(2,1),(3,2),(11,1),(97,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> norm_num

private lemma dyPrime_21713 : Nat.Prime 21713 := by
  apply compressed_certificate (g:=3) [(2,4),(23,1),(59,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num

private lemma dyPrime_24749 : Nat.Prime 24749 := by
  apply compressed_certificate (g:=2) [(2,2),(23,1),(269,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num

private lemma dyPrime_43721 : Nat.Prime 43721 := by
  apply compressed_certificate (g:=3) [(2,3),(5,1),(1093,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num

private lemma dyPrime_44971 : Nat.Prime 44971 := by
  apply compressed_certificate (g:=3) [(2,1),(3,1),(5,1),(1499,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> norm_num

private lemma dyPrime_47459 : Nat.Prime 47459 := by
  apply compressed_certificate (g:=2) [(2,1),(61,1),(389,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num

private lemma dyPrime_87443 : Nat.Prime 87443 := by
  apply compressed_certificate (g:=2) [(2,1),(43721,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl <;> first | exact dyPrime_43721 | norm_num

private lemma dyPrime_146477 : Nat.Prime 146477 := by
  apply compressed_certificate (g:=2) [(2,2),(11,1),(3329,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num

private lemma dyPrime_345727 : Nat.Prime 345727 := by
  apply compressed_certificate (g:=3) [(2,1),(3,2),(19207,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> first | exact dyPrime_19207 | norm_num

private lemma dyPrime_537091 : Nat.Prime 537091 := by
  apply compressed_certificate (g:=7) [(2,1),(3,1),(5,1),(17903,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> first | exact dyPrime_17903 | norm_num

private lemma dyPrime_3222547 : Nat.Prime 3222547 := by
  apply compressed_certificate (g:=2) [(2,1),(3,1),(537091,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> first | exact dyPrime_537091 | norm_num

private lemma dyPrime_3457271 : Nat.Prime 3457271 := by
  apply compressed_certificate (g:=11) [(2,1),(5,1),(345727,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> first | exact dyPrime_345727 | norm_num

private lemma dyPrime_4169729 : Nat.Prime 4169729 := by
  apply compressed_certificate (g:=3) [(2,13),(509,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl <;> norm_num

private lemma dyPrime_6914543 : Nat.Prime 6914543 := by
  apply compressed_certificate (g:=5) [(2,1),(3457271,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl <;> first | exact dyPrime_3457271 | norm_num

private lemma dyPrime_166560769 : Nat.Prime 166560769 := by
  apply compressed_certificate (g:=13) [(2,10),(3,2),(11,1),(31,1),(53,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma dyPrime_330301441 : Nat.Prime 330301441 := by
  apply compressed_certificate (g:=22) [(2,20),(3,2),(5,1),(7,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> norm_num

private lemma dyPrime_6115414751 : Nat.Prime 6115414751 := by
  apply compressed_certificate (g:=19) [(2,1),(5,3),(167,1),(146477,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> first | exact dyPrime_146477 | norm_num

private lemma dyPrime_29918035969 : Nat.Prime 29918035969 := by
  apply compressed_certificate (g:=14) [(2,16),(3,1),(19,1),(8009,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> norm_num

private lemma dyPrime_52556480513 : Nat.Prime 52556480513 := by
  apply compressed_certificate (g:=3) [(2,14),(1709,1),(1877,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num

private lemma dyPrime_796870574081 : Nat.Prime 796870574081 := by
  apply compressed_certificate (g:=11) [(2,20),(5,1),(7,1),(21713,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> first | exact dyPrime_21713 | norm_num

private lemma dyPrime_951618129101 : Nat.Prime 951618129101 := by
  apply compressed_certificate (g:=3) [(2,2),(5,2),(2953,1),(3222547,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> first | exact dyPrime_3222547 | norm_num

private lemma dyPrime_1060999004161 : Nat.Prime 1060999004161 := by
  apply compressed_certificate (g:=7) [(2,19),(3,2),(5,1),(44971,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> first | exact dyPrime_44971 | norm_num

private lemma dyPrime_9516181291009 : Nat.Prime 9516181291009 := by
  apply compressed_certificate (g:=11) [(2,16),(3,1),(7,1),(6914543,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> first | exact dyPrime_6914543 | norm_num

private lemma dyPrime_150292432920577 : Nat.Prime 150292432920577 := by
  apply compressed_certificate (g:=5) [(2,13),(3,1),(6115414751,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> first | exact dyPrime_6115414751 | norm_num

private lemma dyPrime_21893 : Nat.Prime 21893 := by
  apply compressed_certificate (g:=2) [(2,2),(13,1),(421,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num

private lemma dyPrime_53773 : Nat.Prime 53773 := by
  apply compressed_certificate (g:=2) [(2,2),(3,1),(4481,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num

private lemma dyPrime_56611 : Nat.Prime 56611 := by
  apply compressed_certificate (g:=26) [(2,1),(3,2),(5,1),(17,1),(37,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma dyPrime_59393 : Nat.Prime 59393 := by
  apply compressed_certificate (g:=5) [(2,11),(29,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl <;> norm_num

private lemma dyPrime_64853 : Nat.Prime 64853 := by
  apply compressed_certificate (g:=2) [(2,2),(31,1),(523,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num

private lemma dyPrime_120833 : Nat.Prime 120833 := by
  apply compressed_certificate (g:=3) [(2,11),(59,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl <;> norm_num

private lemma dyPrime_129707 : Nat.Prime 129707 := by
  apply compressed_certificate (g:=2) [(2,1),(64853,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl <;> first | exact dyPrime_64853 | norm_num

private lemma dyPrime_138241 : Nat.Prime 138241 := by
  apply compressed_certificate (g:=7) [(2,10),(3,3),(5,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num

private lemma dyPrime_151553 : Nat.Prime 151553 := by
  apply compressed_certificate (g:=3) [(2,12),(37,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl <;> norm_num

private lemma dyPrime_176129 : Nat.Prime 176129 := by
  apply compressed_certificate (g:=3) [(2,12),(43,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl <;> norm_num

private lemma dyPrime_329729 : Nat.Prime 329729 := by
  apply compressed_certificate (g:=3) [(2,11),(7,1),(23,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num

private lemma dyPrime_420557 : Nat.Prime 420557 := by
  apply compressed_certificate (g:=2) [(2,2),(47,1),(2237,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num

private lemma dyPrime_557057 : Nat.Prime 557057 := by
  apply compressed_certificate (g:=3) [(2,15),(17,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl <;> norm_num

private lemma dyPrime_778241 : Nat.Prime 778241 := by
  apply compressed_certificate (g:=6) [(2,13),(5,1),(19,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num

private lemma dyPrime_1051649 : Nat.Prime 1051649 := by
  apply compressed_certificate (g:=3) [(2,10),(13,1),(79,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num

private lemma dyPrime_1198081 : Nat.Prime 1198081 := by
  apply compressed_certificate (g:=14) [(2,11),(3,2),(5,1),(13,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> norm_num

private lemma dyPrime_1841153 : Nat.Prime 1841153 := by
  apply compressed_certificate (g:=3) [(2,11),(29,1),(31,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num

private lemma dyPrime_2714731 : Nat.Prime 2714731 := by
  apply compressed_certificate (g:=2) [(2,1),(3,1),(5,1),(17,1),(5323,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma dyPrime_3032801 : Nat.Prime 3032801 := by
  apply compressed_certificate (g:=3) [(2,5),(5,2),(17,1),(223,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> norm_num

private lemma dyPrime_4205569 : Nat.Prime 4205569 := by
  apply compressed_certificate (g:=29) [(2,10),(3,1),(37,2)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num

private lemma dyPrime_5019649 : Nat.Prime 5019649 := by
  apply compressed_certificate (g:=7) [(2,11),(3,1),(19,1),(43,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> norm_num

private lemma dyPrime_7760897 : Nat.Prime 7760897 := by
  apply compressed_certificate (g:=3) [(2,10),(11,1),(13,1),(53,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> norm_num

private lemma dyPrime_10039297 : Nat.Prime 10039297 := by
  apply compressed_certificate (g:=13) [(2,12),(3,1),(19,1),(43,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> norm_num

private lemma dyPrime_346364929 : Nat.Prime 346364929 := by
  apply compressed_certificate (g:=23) [(2,10),(3,2),(7,2),(13,1),(59,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma dyPrime_11982063617 : Nat.Prime 11982063617 := by
  apply compressed_certificate (g:=3) [(2,11),(53,1),(59,1),(1871,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> norm_num

private lemma dyPrime_17043081217 : Nat.Prime 17043081217 := by
  apply compressed_certificate (g:=5) [(2,11),(3,1),(7,2),(56611,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> first | exact dyPrime_56611 | norm_num

private lemma dyPrime_74653163447 : Nat.Prime 74653163447 := by
  apply compressed_certificate (g:=5) [(2,1),(733,1),(947,1),(53773,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> first | exact dyPrime_53773 | norm_num

private lemma dyPrime_28590369924278273 : Nat.Prime 28590369924278273 := by
  apply compressed_certificate (g:=5) [(2,11),(11,1),(17,1),(74653163447,1)] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> first | exact dyPrime_74653163447 | norm_num

private lemma root_of_hex {q d : ℕ} (digits : List ℕ) (qp : q.Prime)
    (de : digits.foldl (fun x k => x*16+k) 0 = d)
    (re : digits.foldl (fun x k => (x^16*17^k)%q) 1 = q-1) : q ∣ 17^d+1 := by
  have ev := digit_power q 17 digits 0 1 (by simp)
  rw [de,re] at ev
  norm_num only [Nat.cast_ofNat] at ev
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [← ev, ← Nat.cast_add_one]
  have plus : q-1+1=q := by have := qp.pos; omega
  rw [plus,ZMod.natCast_self]

private lemma seed_root {n d w q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (eq : n.factorization 17 = d*w) (wo : Odd w)
    (qp : q.Prime) (q2 : q ≠ 2) (hd : q ∣ 17^d+1) : q ∣ n := by
  obtain ⟨z,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' rep
  have hm := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 17),z,h.2.ne'⟩
  have seed : q ∣ 1+17^(n.factorization 17) := by
    rw [Nat.add_comm,eq,pow_mul]
    exact hd.trans (by simpa using wo.nat_add_dvd_pow_add_pow (17^d) 1)
  have v := seed.trans (Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) hm)
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at v
  exact (qp.dvd_mul.mp v).resolve_left (fun bad => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp bad))

private lemma cannot_supply_square {n q s : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (qp : q.Prime) (q2 : q ≠ 2) (q17 : q ≠ 17) (qn : q ∣ n)
    (sp : s.Prime) (s2 : s ≠ 2) (s17 : s ≠ 17) (sq : s^2 ∣ q+1) : False := by
  obtain ⟨_,simple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' rep
  have hm := Nat.mem_primeFactors.mpr ⟨qp,qn,h.2.ne'⟩
  have d := Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) hm
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at d
  change 1+q^n.factorization q ∣ _ at d
  rw [simple q hm q2 q17,pow_one,Nat.add_comm] at d
  have co := ((Nat.coprime_primes sp Nat.prime_two).mpr s2).pow_left 2
  exact s17 ((rep s).mp ⟨sp,s2,co.dvd_of_dvd_mul_left (sq.trans d)⟩)
private def pathTip (q : ℕ) : List ℕ → ℕ
  | [] => q
  | p::xs => pathTip p xs

private def validSeedPath (C : List ℕ) (q : ℕ) : List ℕ → Bool
  | [] => true
  | p::xs => decide (p ∈ C ∧ p ∣ q+1) && validSeedPath C p xs

private lemma seedPath_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17) (C : List ℕ)
    (prime : ∀ p∈C, p.Prime ∧ p≠2 ∧ p≠17) (xs : List ℕ) {q : ℕ}
    (qm : q∈C) (qn : q∣n) (ok : validSeedPath C q xs = true) :
    pathTip q xs ∈ C ∧ pathTip q xs ∣ n := by
  induction xs generalizing q with
  | nil => exact ⟨qm,qn⟩
  | cons p xs ih =>
    obtain ⟨v,next⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨pm,dp⟩ := of_decide_eq_true v
    obtain ⟨pp,p2,p17⟩ := prime p pm
    obtain ⟨qp,q2,q17⟩ := prime q qm
    exact ih pm (successor_sources h rep pp p2 p17 qp q2 q17 qn dp).1 next

private structure SeedCut where
  d : ℕ
  root : ℕ
  s : ℕ
  left : List ℕ
  right : Option (List ℕ)

private def validSeedCut (C : List ℕ) (z : SeedCut) : Bool :=
  decide (z.root ∈ C ∧ z.s ∈ C ∧
    (certificateDigits z.d).foldl (fun x k => x*16+k) 0 = z.d ∧
    (certificateDigits z.d).foldl (fun x k => (x^16*17^k)%z.root) 1 = z.root-1 ∧
    validSeedPath C z.root z.left = true) &&
  match z.right with
  | none => decide (z.s^2 ∣ pathTip z.root z.left + 1)
  | some ys => decide (validSeedPath C z.root ys = true ∧
      z.s ∣ pathTip z.root z.left + 1 ∧ z.s ∣ pathTip z.root ys + 1 ∧
      pathTip z.root z.left ≠ pathTip z.root ys)

private lemma seedCut_impossible {n w : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17) (C : List ℕ)
    (prime : ∀ p∈C, p.Prime ∧ p≠2 ∧ p≠17) (z : SeedCut)
    (eq : n.factorization 17=z.d*w) (wo : Odd w) (good : validSeedCut C z = true) : False := by
  obtain ⟨header,ends⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨qr,sr,de,re,lv⟩ := of_decide_eq_true header
  obtain ⟨qp,q2,_⟩ := prime _ qr
  obtain ⟨sp,s2,s17⟩ := prime _ sr
  have qn := seed_root h rep eq wo qp q2 (root_of_hex _ qp de re)
  obtain ⟨lm,ld⟩ := seedPath_dvd h rep C prime z.left qr qn lv
  obtain ⟨lp,l2,l17⟩ := prime _ lm
  cases e : z.right with
  | none =>
    rw [e] at ends
    exact cannot_supply_square h rep lp l2 l17 ld sp s2 s17 (of_decide_eq_true ends)
  | some ys =>
    rw [e] at ends
    obtain ⟨rv,ls,rs,ne⟩ := of_decide_eq_true ends
    obtain ⟨rm,rd⟩ := seedPath_dvd h rep C prime ys qr qn rv
    obtain ⟨rp,r2,r17⟩ := prime _ rm
    exact ne ((successor_sources h rep sp s2 s17 lp l2 l17 ld ls).2.2.2 _ rp r2 r17 rd rs)

private def seventeenCutPrimes : List ℕ :=
  [3,5,7,13,29,59,71,89,109,227,251,283,521,1049,1061,1229,1697,2039,12289,21893,24749,47459,59393,65537,87443,120833,129707,138241,151553,176129,329729,420557,557057,778241,1051649,1198081,1841153,2714731,3032801,4169729,4205569,5019649,7760897,10039297,166560769,330301441,346364929,11982063617,17043081217,29918035969,52556480513,796870574081,951618129101,1060999004161,9516181291009,150292432920577,28590369924278273]

private lemma seventeenCutPrime_valid (p : ℕ) (hp : p ∈ seventeenCutPrimes) : p.Prime ∧ p≠2 ∧ p≠17 := by
  have h : seventeenCutPrimes.all (fun v => decide (v≠2 ∧ v≠17)) = true := by decide +kernel
  refine ⟨?_,of_decide_eq_true (List.all_eq_true.mp h p hp)⟩
  simp only [seventeenCutPrimes,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact dyPrime_12289
    | exact dyPrime_21893
    | exact dyPrime_24749
    | exact dyPrime_47459
    | exact dyPrime_59393
    | exact prime_65537
    | exact dyPrime_87443
    | exact dyPrime_120833
    | exact dyPrime_129707
    | exact dyPrime_138241
    | exact dyPrime_151553
    | exact dyPrime_176129
    | exact dyPrime_329729
    | exact dyPrime_420557
    | exact dyPrime_557057
    | exact dyPrime_778241
    | exact dyPrime_1051649
    | exact dyPrime_1198081
    | exact dyPrime_1841153
    | exact dyPrime_2714731
    | exact dyPrime_3032801
    | exact dyPrime_4169729
    | exact dyPrime_4205569
    | exact dyPrime_5019649
    | exact dyPrime_7760897
    | exact dyPrime_10039297
    | exact dyPrime_166560769
    | exact dyPrime_330301441
    | exact dyPrime_346364929
    | exact dyPrime_11982063617
    | exact dyPrime_17043081217
    | exact dyPrime_29918035969
    | exact dyPrime_52556480513
    | exact dyPrime_796870574081
    | exact dyPrime_951618129101
    | exact dyPrime_1060999004161
    | exact dyPrime_9516181291009
    | exact dyPrime_150292432920577
    | exact dyPrime_28590369924278273
    | norm_num

/-- Each row supplies an exponent, a seed factor and a forbidden successor square
or two paths to distinct suppliers of one simple prime. In the first nine rows the exponent is a power of two. -/
private def seventeenSeedCuts : List SeedCut := [
  ⟨256,150292432920577,7,[13],some [87443]⟩,
  ⟨2048,52556480513,3,[],none⟩,
  ⟨4096,4169729,3,[1061],none⟩,
  ⟨8192,65537,3,[],none⟩,
  ⟨16384,29918035969,5,[1049],none⟩,
  ⟨32768,9516181291009,3,[951618129101],none⟩,
  ⟨65536,1060999004161,5,[109],some [47459]⟩,
  ⟨131072,330301441,3,[251],none⟩,
  ⟨524288,796870574081,3,[],none⟩,
  ⟨1536,166560769,3,[24749],none⟩,
  ⟨2560,138241,13,[],none⟩,
  ⟨3584,17043081217,3,[2714731,21893,89],none⟩,
  ⟨6656,1051649,3,[],none⟩,
  ⟨8704,28590369924278273,3,[3032801],none⟩,
  ⟨14848,1841153,3,[],some [59]⟩,
  ⟨18944,4205569,3,[5],some [420557]⟩,
  ⟨22016,176129,3,[],none⟩,
  ⟨27136,7760897,3,[],none⟩,
  ⟨30208,346364929,5,[],some [2039]⟩,
  ⟨3072,12289,5,[],some [1229]⟩,
  ⟨5120,778241,3,[129707],none⟩,
  ⟨7168,329729,3,[],some [5]⟩,
  ⟨13312,1198081,3,[1697,283,71],none⟩,
  ⟨17408,557057,3,[],some [227]⟩,
  ⟨29696,59393,3,[521],none⟩,
  ⟨37888,151553,3,[],some [29]⟩,
  ⟨44032,10039297,5,[5019649],none⟩,
  ⟨54272,11982063617,3,[],none⟩,
  ⟨60416,120833,3,[],none⟩]

private def lowOddDivisors : List ℕ := [3,5,7,13,17,29,37,43,53,59]

private lemma checked_seed_cut {n d w : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (eq : n.factorization 17=d*w) (wo : Odd w)
    (known : seventeenSeedCuts.any (fun z => decide (z.d=d)) = true) : False := by
  obtain ⟨z,zm,zd⟩ := List.any_eq_true.mp known
  have valid : seventeenSeedCuts.all (validSeedCut seventeenCutPrimes) = true := by decide +kernel
  exact seedCut_impossible h rep seventeenCutPrimes seventeenCutPrime_valid z
    (by rwa [of_decide_eq_true zd]) wo (List.all_eq_true.mp valid z zm)

private lemma cut_of_low_exponent {n t r w : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ht : t∈([9,10] : List ℕ)) (hr : r∈lowOddDivisors)
    (eq : n.factorization 17=(2^t*r)*w) (wo : Odd w) : False := by
  have table : ([9,10] : List ℕ).all (fun t => lowOddDivisors.all (fun r =>
      seventeenSeedCuts.any (fun z => decide (z.d=2^t*r)))) = true := by decide +kernel
  exact checked_seed_cut h rep eq wo (List.all_eq_true.mp (List.all_eq_true.mp table t ht) r hr)

/-- Nine dyadic valuations are impossible regardless of the binary exponent or the support of the simple primes. -/
theorem excluded_dyadic_seventeen_indices {n t w : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (eq : n.factorization 17 = 2^t*w) (wo : Odd w) :
    t ∉ ({8,11,12,13,14,15,16,17,19} : Finset ℕ) := by
  intro ht
  have mem : t ∈ ([8,11,12,13,14,15,16,17,19] : List ℕ) := by simpa using ht
  have table : ([8,11,12,13,14,15,16,17,19] : List ℕ).all (fun t =>
      seventeenSeedCuts.any (fun z => decide (z.d=2^t))) = true := by decide +kernel
  exact checked_seed_cut h rep eq wo (List.all_eq_true.mp table t mem)

theorem exponent_seventeen_dvd_512 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (he : 256 ∣ n.factorization 17) : 512 ∣ n.factorization 17 := by
  obtain ⟨w,hw⟩ := he
  by_contra bad
  have wo : Odd w := by rw [Nat.odd_iff]; omega
  exact excluded_dyadic_seventeen_indices h rep (t:=8) (w:=w) (by simpa using hw) wo (by decide)

/-- Seven consecutive valuations of the 17-exponent are impossible. -/
theorem exponent_seventeen_dyadic_gap {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (he : 2048 ∣ n.factorization 17) : 262144 ∣ n.factorization 17 := by
  let e := n.factorization 17
  by_cases ez : e = 0
  · change 262144 ∣ e
    rw [ez]; exact dvd_zero _
  obtain ⟨t,w,wo,ee⟩ := Nat.exists_eq_two_pow_mul_odd ez
  have th : 11 ≤ t := by
    by_contra! small
    have oddW := Nat.odd_iff.mp wo
    change 2048 ∣ e at he
    interval_cases t <;> norm_num at ee <;> omega
  have all := excluded_dyadic_seventeen_indices h rep ee wo
  have big : 18 ≤ t := by
    by_contra! small
    interval_cases t <;> exact all (by decide)
  change 2^18 ∣ e
  rw [ee]
  exact (pow_dvd_pow 2 big).trans (dvd_mul_right _ _)

/-- Either the 17-exponent reaches the dyadic threshold or it avoids all ten
odd divisors tested in the two surviving low valuation classes. -/
theorem exponent_seventeen_coprime_or_high {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (he : 256 ∣ n.factorization 17) :
    (n.factorization 17).Coprime 3347939732865 ∨ 262144 ∣ n.factorization 17 := by
  by_contra! bad
  let e := n.factorization 17
  have ez : e ≠ 0 := by rintro zero; exact bad.2 (show 262144∣e by rw [zero]; exact dvd_zero _)
  obtain ⟨t,w,wo,ee⟩ := Nat.exists_eq_two_pow_mul_odd ez
  have larger : 9 ≤ t := by
    have dv := exponent_seventeen_dvd_512 h rep he
    change 512 ∣ e at dv
    by_contra! small
    have := Nat.odd_iff.mp wo
    interval_cases t <;> norm_num at ee <;> omega
  have smaller : t<11 := by
    by_contra! large
    apply bad.2 (exponent_seventeen_dyadic_gap h rep ?_)
    change 2^11 ∣ e
    rw [ee]
    exact (pow_dvd_pow 2 large).trans (dvd_mul_right _ _)
  obtain ⟨r,rp,rex,rb⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad.1
  have hr : r∈lowOddDivisors := by
    have sum : 3347939732865 = (lowOddDivisors).prod := by decide +kernel
    rw [sum] at rb
    have vals : ∀ z ∈ lowOddDivisors, z.Prime := by
      intro z hz
      simp only [lowOddDivisors,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have primeList (l : List ℕ) (good : ∀ z ∈ l,z.Prime) (divides : r∣l.prod) : r∈l := by
      induction l with
      | nil => exact (rp.not_dvd_one divides).elim
      | cons z l ih =>
        rcases rp.dvd_mul.mp divides with left | right
        · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq rp (good z (by simp))).mp left))
        · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => good x (by simp [hx])) right))
    exact primeList _ vals rb
  have r2 : r≠2 := by rintro rfl; exact (by decide : 2 ∉ lowOddDivisors) hr
  have dw : r∣w := (rp.dvd_mul.mp (show r∣2^t*w by simpa only [←ee] using rex)).resolve_left
    (fun v => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow v)))
  obtain ⟨v,ev⟩ := dw
  have vo : Odd v := (Nat.odd_mul.mp (ev ▸ wo)).2
  apply cut_of_low_exponent h rep (t:=t) (r:=r) (w:=v)
  · simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
  · exact hr
  · change e = _; rw [ee,ev]; ring
  · exact vo

theorem exponent_seventeen_three_forces_dyadic {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (he : 256 ∣ n.factorization 17) (h3 : 3 ∣ n.factorization 17) :
    262144 ∣ n.factorization 17 := by
  exact (exponent_seventeen_coprime_or_high h rep he).resolve_left
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨3,by decide,h3,by decide⟩)


/-! Bounds for the least ordinary simple prime remaining after removing the fixed
components 3, 5, 7, 13 and, when present, 67. We use Graham's decreasing
prime paths as formalized by DPS0340 et al., and the residual abundancy
identities and pure-leaf tail decomposition of proxical (PR #53794).
The additional bounds use individually verified parent gaps and charge
each terminal path involving an ordinary core factor to its own supplier. -/

namespace ResidualPrimeBounds

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (tail_bound zleaf_bound facts prime_dvd_prime_pow exists_child two_mul_le path_bound
   one_add_le_B B_step B_nonneg B_anti prod_le_pow_of_card zleaf_form kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (balance_q)

/-- Bound the weight of numbers with successor a power of two times a fixed odd part. -/
private theorem one_fiber {Q : Finset ℕ} {u b : ℕ} (hb : 4 ≤ b)
    (lo : ∀ x ∈ Q, b ≤ x) (form : ∀ x ∈ Q, ∃ k, x + 1 = 2 ^ k * u) :
    ∏ x ∈ Q, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ ((b : ℚ) + 1) / ((b : ℚ) - 3) := by
  apply tail_bound Q.card Q b rfl hb lo
  intro x hx y hy hxy
  obtain ⟨k, hk⟩ := form x hx
  obtain ⟨l, hl⟩ := form y hy
  have hkl : k < l := by
    by_contra! hn
    have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    omega
  have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hkl)
  rw [pow_succ, Nat.mul_right_comm (2 ^ k) 2 u, ← hk, ← hl] at this
  omega

/-- Separate the finitely many low powers of 17 and bound all remaining powers together. -/
private theorem smooth_tail {S : Finset ℕ} {l : ℕ} (hl : 1 ≤ l)
    (b : ℕ → ℕ) (hb : ∀ j < l, 4 ≤ b j)
    (prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (form : ∀ p ∈ S, ∃ k j : ℕ, 1 ≤ k ∧ p + 1 = 2 ^ k * 17 ^ j)
    (lo : ∀ p ∈ S, ∀ k j : ℕ, j < l → p + 1 = 2 ^ k * 17 ^ j → b j ≤ p) :
    ∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      (∏ j ∈ Finset.range l, (((b j : ℕ) : ℚ) + 1) / (((b j : ℕ) : ℚ) - 3)) *
      ((17 : ℚ) ^ l / (17 ^ l - 3)) := by
  classical
  choose! K J spec using form
  let B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
  let low := S.filter (fun p => J p < l)
  have small : ∏ x ∈ low, B x ≤
      ∏ j ∈ Finset.range l, (((b j : ℕ) : ℚ) + 1) / (((b j : ℕ) : ℚ) - 3) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := J) (t := Finset.range l)
      (fun p (hp : p ∈ low) => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
    apply Finset.prod_le_prod
    · intro j _
      apply Finset.prod_nonneg
      intro p hp
      exact B_nonneg (prime p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1.one_le
    · intro j hj
      apply one_fiber (u := 17 ^ j) (hb j (Finset.mem_range.mp hj))
      · intro p hp
        obtain ⟨hp', hpJ⟩ := Finset.mem_filter.mp hp
        have hpS := (Finset.mem_filter.mp hp').1
        exact lo p hpS (K p) j (Finset.mem_range.mp hj) (hpJ ▸ (spec p hpS).2)
      · intro p hp
        obtain ⟨hp', hpJ⟩ := Finset.mem_filter.mp hp
        exact ⟨K p, hpJ ▸ (spec p (Finset.mem_filter.mp hp').1).2⟩
  have large := zleaf_bound (z := 17) (by decide) l hl
      (S.filter (fun p => ¬ J p < l)) (fun p hp => by
        obtain ⟨hpS, hj⟩ := Finset.mem_filter.mp hp
        exact ⟨K p, J p, (spec p hpS).1, Nat.le_of_not_gt hj, (spec p hpS).2⟩)
  change (∏ p ∈ S, B p) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => J p < l)]
  apply mul_le_mul small large
  · exact Finset.prod_nonneg fun p hp => B_nonneg (prime p (Finset.mem_filter.mp hp).1).1.one_le
  · apply Finset.prod_nonneg
    intro j hj
    have h : (4 : ℚ) ≤ b j := by exact_mod_cast hb j (Finset.mem_range.mp hj)
    exact div_nonneg (by linarith) (by linarith)

/-- Follow a decreasing odd-prime-divisor path within the primes left after removing a core.
A path either reaches a pure 2,17 successor or uses one of the available core primes.
Each available prime can end at most one path. -/
private theorem residual_weight_slots {a e l : ℕ} {H : Finset ℕ} (W : ℕ → ℚ) (hH : ∀ p ∈ H, 1 ≤ W p) {P C D : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (available : ∀ p ∈ P \ C, ∀ c ∈ C, c ∣ p + 1 → c ∈ D)
    (base : ∀ p ∈ P \ C, 1 + 1 / (p : ℚ) ≤ W p)
    (upper : ∀ p ∈ P \ C, W p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hstep : ∀ p ∈ P \ C, ∀ q ∈ P \ C, p ∣ q + 1 →
      (1 + 1 / (p : ℚ)) * W q ≤ W p)
    (F : ℕ → ℚ) (hF : ∀ d ∈ D, 1 ≤ F d)
    (cost : ∀ p ∈ P \ C, ∀ d ∈ D, d ∣ p + 1 → W p ≤ F d)
    (hl : 1 ≤ l) (b : ℕ → ℕ) (hb : ∀ j < l, 4 ≤ b j)
    (lo : ∀ p ∈ P \ C, p ∉ H → ∀ k j : ℕ, j < l → p + 1 = 2 ^ k * 17 ^ j → b j ≤ p) :
    ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) ≤
      ((∏ p ∈ H, W p) * ((∏ j ∈ Finset.range l, (((b j : ℕ) : ℚ) + 1) / (((b j : ℕ) : ℚ) - 3)) *
       ((17 : ℚ) ^ l / (17 ^ l - 3)))) * (∏ d ∈ D, F d) := by
  classical
  let Q := P \ C
  let B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have prime (p : ℕ) (hp : p ∈ Q) := hP p (Finset.mem_sdiff.mp hp).1
  obtain ⟨close, _, unique, _⟩ := facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 17)) E
  obtain ⟨g, hg⟩ := exists_child ({17} : Finset ℕ)
  have neOne {p : ℕ} (h : g p ∈ Q) : g p ≠ 1 := (prime _ h).1.ne_one
  have step (p : ℕ) (hp : p ∈ Q) (hc : g p ∈ Q) : 2 * g p ≤ p + 1 :=
    two_mul_le (prime _ hc).1 (prime _ hc).2 (prime _ hp).1 (prime _ hp).2 (hg p).1
  have inj {p r : ℕ} (hp : p ∈ Q) (hr : r ∈ Q) (hn : g p ≠ 1) (eq : g p = g r) : p = r := by
    obtain ⟨hc, h2, h17⟩ := (hg p).2.2.1 hn
    exact unique _ hc h2 h17 p (Finset.mem_sdiff.mp hp).1 r (Finset.mem_sdiff.mp hr).1
      (hg p).1 (eq ▸ (hg r).1)
  let L := Q.filter (fun p => g p ∉ Q)
  have nonneg (p : ℕ) (hp : p ∈ Q) : 0 ≤ W p := (by positivity : (0 : ℚ) ≤ 1 + 1 / (p : ℚ)).trans (base p hp)
  have path : ∏ p ∈ Q, (1 + 1 / (p : ℚ)) ≤ ∏ p ∈ L, W p :=
    path_bound g W Q.card Q rfl (fun p hp => (prime p hp).1.pos)
      (fun p hp hc => by have := step p hp hc; have := (prime _ hc).1.two_le; omega)
      (fun _ hp _ hr hc eq => inj hp hr (neOne hc) eq)
      base (fun p hp hc => hstep _ hc _ hp (hg p).1)
  let S := L.filter (fun p => g p = 1)
  let X := L.filter (fun p => ¬ g p = 1)
  have toQ {p : ℕ} (hp : p ∈ L) : p ∈ Q := (Finset.mem_filter.mp hp).1
  have toS {p : ℕ} (hp : p ∈ S) : p ∈ Q := toQ (Finset.mem_filter.mp hp).1
  have toX {p : ℕ} (hp : p ∈ X) : p ∈ Q := toQ (Finset.mem_filter.mp hp).1
  have form (p : ℕ) (hp : p ∈ S) : ∃ k j : ℕ, 1 ≤ k ∧ p + 1 = 2 ^ k * 17 ^ j := by
    have hleaf := (hg p).2.1 (Finset.mem_filter.mp hp).2
    by_cases pow2 : ∃ k : ℕ, p + 1 = 2 ^ k
    · obtain ⟨k, hk⟩ := pow2
      exact ⟨k, 0, by
        by_contra! h
        have hz : k = 0 := by omega
        have := (prime p (toS hp)).1.pos
        simp [hz] at hk
        omega, by simpa using hk⟩
    · obtain ⟨k, j, hk, _, hj⟩ := zleaf_form (by decide : Nat.Prime 17) (by decide)
          (prime p (toS hp)).1 (prime p (toS hp)).2 hleaf pow2
      exact ⟨k, j, hk, hj⟩
  have label (p : ℕ) (hpX : p ∈ X) : g p ∈ D := by
    obtain ⟨hpL, hn⟩ := Finset.mem_filter.mp hpX
    obtain ⟨hc, h2, h17⟩ := (hg p).2.2.1 hn
    have hgp := close (g p) hc h2 h17 p (Finset.mem_sdiff.mp (toX hpX)).1 (hg p).1
    have hcC : g p ∈ C := by
      by_contra hno
      exact (Finset.mem_filter.mp hpL).2 (Finset.mem_sdiff.mpr ⟨hgp, hno⟩)
    exact available p (toX hpX) (g p) hcC (hg p).1
  have assign : Set.InjOn g ↑X := fun p hp r hr eq =>
    inj (toX hp) (toX hr) (Finset.mem_filter.mp (show p ∈ X from hp)).2 eq
  have xweight : ∏ p ∈ X, W p ≤ ∏ d ∈ D, F d := by
    calc
      ∏ p ∈ X, W p ≤ ∏ p ∈ X, F (g p) :=
        Finset.prod_le_prod (fun p hp => nonneg p (toX hp))
          (fun p hp => cost p (toX hp) (g p) (label p hp) (hg p).1)
      _ = ∏ d ∈ X.image g, F d := (Finset.prod_image assign).symm
      _ ≤ _ := by
        apply Finset.prod_le_prod_of_subset_of_one_le
        · intro d hd
          obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
          exact label p hp
        · intro d hd
          obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
          exact zero_le_one.trans (hF _ (label p hp))
        · exact fun d hd _ => hF d hd
  let G := S.filter (fun p => p ∈ H)
  let N := S.filter (fun p => p ∉ H)
  have hn : ∏ p ∈ N, B p ≤ _ := smooth_tail hl b hb
    (fun p hp => prime p (toS (Finset.mem_filter.mp hp).1))
    (fun p hp => form p (Finset.mem_filter.mp hp).1)
    (fun p hp => lo p (toS (Finset.mem_filter.mp hp).1) (Finset.mem_filter.mp hp).2)
  have hur : ∏ p ∈ N, W p ≤ ∏ p ∈ N, B p := Finset.prod_le_prod
    (fun p hp => nonneg p (toS (Finset.mem_filter.mp hp).1))
    (fun p hp => upper p (toS (Finset.mem_filter.mp hp).1))
  have hg₀ : ∏ p ∈ G, W p ≤ ∏ p ∈ H, W p := by
    apply Finset.prod_le_prod_of_subset_of_one_le (fun p hp => (Finset.mem_filter.mp hp).2)
    · intro p hp
      exact nonneg p (toS (Finset.mem_filter.mp hp).1)
    · exact fun p hp _ => hH p hp
  have sw := mul_le_mul hg₀ (hur.trans hn)
    (Finset.prod_nonneg fun p (hp : p ∈ N) => nonneg p (toS (Finset.mem_filter.mp hp).1))
    (Finset.prod_nonneg fun p hp => (zero_le_one.trans (hH p hp)))
  change (∏ p ∈ S.filter (fun p => p ∈ H), W p) * (∏ p ∈ S.filter (fun p => ¬p ∈ H), W p) ≤ _ at sw
  rw [Finset.prod_filter_mul_prod_filter_not S] at sw
  apply path.trans
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun p => g p = 1)]
  exact mul_le_mul sw xweight
    (Finset.prod_nonneg fun p hp => nonneg p (toX hp))
    (le_trans (Finset.prod_nonneg fun p hp => nonneg p (toS hp)) sw)

private theorem composite_of_divisor {p : ℕ} {witnesses : Finset ℕ}
    (h : ∃ d ∈ witnesses, 1 < d ∧ d < p ∧ d ∣ p) : ¬ p.Prime := by
  obtain ⟨d, _, h1, h2, hd⟩ := h
  intro prime
  rcases (Nat.dvd_prime prime).mp hd with eq | eq <;> omega

/-- A finite check of the low powers suffices because every remaining power of two
already exceeds the proposed bound. -/
private theorem fiber_floor_ex {t l : ℕ} {H : Finset ℕ} {b : ℕ → ℕ}
    (witnesses : Finset ℕ)
    (cap : ∀ j < l, b j < 2 ^ 20)
    (table : ∀ k : Fin 20, ∀ j : Fin l, let p := 2 ^ k.val * 17 ^ j.val - 1
      t < p → p ∉ H → p < b j.val → ∃ d ∈ witnesses, 1 < d ∧ d < p ∧ d ∣ p)
    {p k j : ℕ} (hp : p.Prime) (ht : t < p) (hH : p ∉ H) (hj : j < l)
    (eq : p + 1 = 2 ^ k * 17 ^ j) : b j ≤ p := by
  by_contra! small
  have hk : k < 20 := by
    by_contra! large
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) large
    have hprod := Nat.le_mul_of_pos_right (2 ^ k) (by positivity : 0 < 17 ^ j)
    have := cap j hj
    omega
  have ep : 2 ^ k * 17 ^ j - 1 = p := by omega
  have h := table ⟨k, hk⟩ ⟨j, hj⟩
  dsimp only at h
  rw [ep] at h
  exact composite_of_divisor (h ht hH small) hp

/-- Remove the known components from the exact unitary abundancy identity. -/
private theorem residual_eq {a e : ℕ} {P C : Finset ℕ} {R : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (sub : C ⊆ P) (core : R * (∏ p ∈ C, (1 + 1 / (p : ℚ))) = 2) :
    (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
      ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) = R := by
  have eq := balance_q hP (by positivity : 0 < 17 ^ e) E
  have seed : ((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ) = 1 + 1 / (17 : ℚ) ^ e := by
    push_cast
    field_simp
    ring
  rw [seed, ← Finset.prod_sdiff (f := fun p : ℕ => 1 + 1 / (p : ℚ)) sub] at eq
  have pos : 0 < ∏ p ∈ C, (1 + 1 / (p : ℚ)) := Finset.prod_pos fun _ _ => by positivity
  apply mul_right_cancel₀ pos.ne'
  rw [mul_assoc, eq, core]

private abbrev C0 : Finset ℕ := {3,5,7,13,67}
private abbrev D0 : Finset ℕ := {5,13,67}
private abbrev C1 : Finset ℕ := {3,5,7,13,67,6967}
private abbrev D1 : Finset ℕ := {5,6967}
private abbrev atom (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
private abbrev bw (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private abbrev ppm (r : ℕ) : ℚ := 1 + (r : ℚ) / 1000000
private abbrev shellShape (k : ℕ) : Prop :=
  ∃ i : Fin 13, ∃ j : Fin 4, ∃ u v w : Fin 2,
    k = 2 ^ i.val * 17 ^ j.val * 5 ^ u.val * 13 ^ v.val * 67 ^ w.val
private abbrev shellValid (q : ℕ) : Prop :=
  q.Prime ∧ ¬ 25 ∣ q + 1 ∧ ¬ 169 ∣ q + 1 ∧ ¬ 4489 ∣ q + 1

private theorem small_cofactor_shape {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (far : ∀ p ∈ P \ C0, 5119 ≤ p)
    (available : ∀ p ∈ P \ C0, ∀ c ∈ C0, c ∣ p + 1 → c ∈ D0)
    {q : ℕ} (hq : q ∈ P \ C0) {k : ℕ} (hpos : 0 < k) (hk : k < 5119) (hd : k ∣ q + 1) :
    shellShape k := by
  obtain ⟨close, _, _, _, _, sq, _⟩ := facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 17)) E
  have support : k.primeFactors ⊆ ({2,17,5,13,67} : Finset ℕ) := by
    intro c hc
    obtain ⟨pc,dc,_⟩ := Nat.mem_primeFactors.mp hc
    by_cases h2 : c = 2
    · simp [h2]
    by_cases h17 : c = 17
    · simp [h17]
    have dvd := dc.trans hd
    have cp := close c pc h2 (by simpa using h17) q (Finset.mem_sdiff.mp hq).1 dvd
    have cc : c ∈ C0 := by
      by_contra! nc
      have low := far c (Finset.mem_sdiff.mpr ⟨cp,nc⟩)
      have lim := Nat.le_of_dvd hpos dc
      omega
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (available q hq c cc dvd))
  have sqcap {c : ℕ} (pc : c.Prime) (h2 : c ≠ 2) (hz : c ∉ ({17} : Finset ℕ)) :
      k.factorization c < 2 := by
    by_contra! big
    have dvd := (pc.pow_dvd_iff_le_factorization hpos.ne').mpr big
    exact sq c pc h2 hz q (Finset.mem_sdiff.mp hq).1 (by simpa [pow_two] using dvd.trans hd)
  have expcap {c j : ℕ} (pc : c.Prime) (large : 5119 ≤ c ^ j) : k.factorization c < j := by
    by_contra! big
    have := Nat.le_of_dvd hpos ((pc.pow_dvd_iff_le_factorization hpos.ne').mpr big)
    omega
  refine ⟨⟨_,expcap (c := 2) (j := 13) (by decide) (by decide)⟩,
    ⟨_,expcap (c := 17) (j := 4) (by decide) (by decide)⟩,
    ⟨_,sqcap (c := 5) (by decide) (by decide) (by decide)⟩,
    ⟨_,sqcap (c := 13) (by decide) (by decide) (by decide)⟩,
    ⟨_,sqcap (c := 67) (by decide) (by decide) (by decide)⟩, ?_⟩
  calc k = ∏ c ∈ k.primeFactors, c ^ k.factorization c := Nat.prod_primeFactors_pow_factorization hpos.ne'
       _ = ∏ c ∈ ({2,17,5,13,67} : Finset ℕ), c ^ k.factorization c := by
            apply Finset.prod_subset support
            intro c _ nc
            have zero : k.factorization c = 0 := Finsupp.notMem_support_iff.mp (by simpa using nc)
            simp [zero]
       _ = _ := by simp [Finset.prod_insert, mul_assoc]

private theorem shell_gap {d t q : ℕ} {exc witnesses : Finset ℕ}
    (cap : t + 1 ≤ d * 5119) (table : ∀ i : Fin 13, ∀ j : Fin 4, ∀ u v w : Fin 2,
      let p := d * (2 ^ i.val * 17 ^ j.val * 5 ^ u.val * 13 ^ v.val * 67 ^ w.val) - 1
      5119 ≤ p → p < t → p ∈ exc ∨ (∃ f ∈ witnesses, 1 < f ∧ f < p ∧ f ∣ p) ∨
      25 ∣ p + 1 ∨ 169 ∣ p + 1 ∨ 4489 ∣ p + 1)
    (large : 5119 ≤ q) (valid : shellValid q)
    (form : ∀ k, 0 < k → k < 5119 → k ∣ q + 1 → shellShape k)
    (div : d ∣ q + 1) : q ∈ exc ∨ t ≤ q := by
  by_contra! bad
  obtain ⟨k,hk⟩ := div
  have hpos : 0 < k := by
    cases k with
    | zero => simp at hk
    | succ => exact Nat.succ_pos _
  have small : k < 5119 := by
    by_contra! h
    have hle := Nat.mul_le_mul_left d h
    omega
  obtain ⟨i,j,u,v,w,hs⟩ := form k hpos small (hk ▸ dvd_mul_left _ _)
  have eq : d * (2 ^ i.val * 17 ^ j.val * 5 ^ u.val * 13 ^ v.val * 67 ^ w.val) - 1 = q := by
    rw [← hs]; omega
  have h := table i j u v w
  dsimp only at h
  rw [eq] at h
  rcases h large bad.2 with hit | cx | d5 | d13 | d67
  · exact bad.1 hit
  · exact composite_of_divisor cx valid.1
  · exact valid.2.1 d5
  · exact valid.2.2.1 d13
  · exact valid.2.2.2 d67
private abbrev shellForm (q : ℕ) : Prop := ∀ k, 0 < k → k < 5119 → k ∣ q + 1 → shellShape k

private theorem gap5 {q : ℕ} (large : 5119 ≤ q) (valid : shellValid q)
    (form : shellForm q) (dv : 5 ∣ q + 1) : q ∈ ({5119,5779,8839} : Finset ℕ) ∨ 9806 ≤ q :=
  shell_gap (witnesses := {2,3,23}) (by decide) (by decide +kernel) large valid form dv

private theorem gap13 {q : ℕ} (large : 5119 ≤ q) (valid : shellValid q)
    (form : shellForm q) (dv : 13 ∣ q + 1) : q ∈ ({6967,8839} : Finset ℕ) ∨ 14086 ≤ q :=
  shell_gap (witnesses := {3,5,11}) (by decide) (by decide +kernel) large valid form dv

private theorem gap67 {q : ℕ} (large : 5119 ≤ q) (valid : shellValid q)
    (form : shellForm q) (dv : 67 ∣ q + 1) : q ∈ ({6967,17419,18223} : Finset ℕ) ∨ 21741 ≤ q :=
  shell_gap (witnesses := {2,3,5,7,11,23}) (by decide) (by decide +kernel) large valid form dv

private theorem gap6967 {q : ℕ} (large : 5119 ≤ q) (valid : shellValid q)
    (form : shellForm q) (dv : 6967 ∣ q + 1) : q ∈ ({13933} : Finset ℕ) ∨ 24694 ≤ q :=
  shell_gap (witnesses := {2}) (by decide) (by decide +kernel) large valid form dv

private theorem gap5119 {q : ℕ} (large : 5119 ≤ q) (valid : shellValid q)
    (form : shellForm q) (dv : 5119 ∣ q + 1) : q ∈ (∅ : Finset ℕ) ∨ 245711 ≤ q :=
  shell_gap (witnesses := {2,3,7,17,29,31,37}) (by decide) (by decide +kernel) large valid form dv

private theorem gap5779 {q : ℕ} (large : 5119 ≤ q) (valid : shellValid q)
    (form : shellForm q) (dv : 5779 ∣ q + 1) : q ∈ (∅ : Finset ℕ) ∨ 92463 ≤ q :=
  shell_gap (witnesses := {2,3,7,83}) (by decide) (by decide +kernel) large valid form dv

private theorem gap8839 {q : ℕ} (large : 5119 ≤ q) (valid : shellValid q)
    (form : shellForm q) (dv : 8839 ∣ q + 1) : q ∈ (∅ : Finset ℕ) ∨ 70711 ≤ q :=
  shell_gap (witnesses := {2,3,11}) (by decide) (by decide +kernel) large valid form dv

private theorem gap8191 {q : ℕ} (large : 5119 ≤ q) (valid : shellValid q)
    (form : shellForm q) (dv : 8191 ∣ q + 1) : q ∈ ({16381} : Finset ℕ) ∨ 32763 ≤ q :=
  shell_gap (witnesses := {2}) (by decide) (by decide +kernel) large valid form dv

private theorem gap16381 {q : ℕ} (large : 5119 ≤ q) (valid : shellValid q)
    (form : shellForm q) (dv : 16381 ∣ q + 1) : q ∈ (∅ : Finset ℕ) ∨ 327619 ≤ q :=
  shell_gap (witnesses := {2,3,7,181}) (by decide) (by decide +kernel) large valid form dv

private theorem gap78607 {q : ℕ} (large : 5119 ≤ q) (valid : shellValid q)
    (form : shellForm q) (dv : 78607 ∣ q + 1) : q ∈ (∅ : Finset ℕ) ∨ 1257711 ≤ q :=
  shell_gap (witnesses := {2,3,5,7}) (by decide) (by decide +kernel) large valid form dv

private theorem gap131071 {q : ℕ} (large : 5119 ≤ q) (valid : shellValid q)
    (form : shellForm q) (dv : 131071 ∣ q + 1) : q ∈ (∅ : Finset ℕ) ∨ 1048567 ≤ q :=
  shell_gap (witnesses := {2,3,11}) (by decide) (by decide +kernel) large valid form dv

private theorem gap13933 {q : ℕ} (large : 5119 ≤ q) (valid : shellValid q)
    (form : shellForm q) (dv : 13933 ∣ q + 1) : q ∈ (∅ : Finset ℕ) ∨ 222927 ≤ q :=
  shell_gap (witnesses := {2,3,5,11}) (by decide) (by decide +kernel) large valid form dv

private theorem gap17419 {q : ℕ} (large : 5119 ≤ q) (valid : shellValid q)
    (form : shellForm q) (dv : 17419 ∣ q + 1) : q ∈ (∅ : Finset ℕ) ∨ 69675 ≤ q :=
  shell_gap (witnesses := {2,11}) (by decide) (by decide +kernel) large valid form dv

private theorem gap18223 {q : ℕ} (large : 5119 ≤ q) (valid : shellValid q)
    (form : shellForm q) (dv : 18223 ∣ q + 1) : q ∈ (∅ : Finset ℕ) ∨ 72891 ≤ q :=
  shell_gap (witnesses := {2,5}) (by decide) (by decide +kernel) large valid form dv

private abbrev refined : Finset ℕ := {5119,5779,8839,8191,16381,78607,131071,13933,17419,18223}
private def W5119 (p : ℕ) : ℚ :=
  if p ∈ refined then ppm (if p = 5119 then 204 else if p = 5779 then 195 else if p = 8839 then 142 else if p = 8191 then 191 else if p = 16381 then 68 else if p = 78607 then 15 else if p = 131071 then 10 else if p = 13933 then 81 else if p = 17419 then 87 else 83)
  else bw p

private theorem path_weights5119 {Q : Finset ℕ}
    (pr : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (far : ∀ q ∈ Q, 5119 ≤ q) (ok : ∀ q ∈ Q, shellValid q) (shape : ∀ q ∈ Q, shellForm q) :
    (∀ p ∈ Q, atom p ≤ W5119 p) ∧ (∀ p ∈ Q, W5119 p ≤ bw p) ∧
    (∀ p ∈ Q, ∀ q ∈ Q, p ∣ q + 1 → atom p * W5119 q ≤ W5119 p) := by
  have upper (p : ℕ) (hp : p ∈ Q) : W5119 p ≤ bw p := by
    by_cases hs : p ∈ refined
    · exact (by decide +kernel : ∀ r ∈ refined, W5119 r ≤ bw r) p hs
    · simp [W5119, hs]
  refine ⟨?_, upper, ?_⟩
  · intro p hp
    by_cases hs : p ∈ refined
    · exact (by decide +kernel : ∀ r ∈ refined, atom r ≤ W5119 r) p hs
    · simpa [W5119, hs, atom, bw] using one_add_le_B (pr p hp).1.two_le
  intro p hp q hq hd
  have unrefined {t : ℕ} (ht : 2 ≤ t) (hq' : t ≤ q) (ar : atom p * bw t ≤ W5119 p) :
      atom p * W5119 q ≤ W5119 p :=
    (mul_le_mul_of_nonneg_left ((upper q hq).trans (B_anti ht hq')) (by positivity)).trans ar
  by_cases hs : p ∈ refined
  swap
  · rw [show W5119 p = bw p by simp [W5119, hs]]
    exact (mul_le_mul_of_nonneg_left (upper q hq) (by positivity)).trans
      (B_step (pr p hp).1.two_le (two_mul_le (pr p hp).1 (pr p hp).2 (pr q hq).1 (pr q hq).2 hd))
  simp only [refined, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hx := gap5119 (far q hq) (ok q hq) (shape q hq) hd
    exact unrefined (by decide) (hx.resolve_left (Finset.notMem_empty _)) (by decide +kernel)
  · have hx := gap5779 (far q hq) (ok q hq) (shape q hq) hd
    exact unrefined (by decide) (hx.resolve_left (Finset.notMem_empty _)) (by decide +kernel)
  · have hx := gap8839 (far q hq) (ok q hq) (shape q hq) hd
    exact unrefined (by decide) (hx.resolve_left (Finset.notMem_empty _)) (by decide +kernel)
  · rcases gap8191 (far q hq) (ok q hq) (shape q hq) hd with hx | hx
    · have eq := Finset.mem_singleton.mp hx
      subst q
      decide +kernel
    · exact unrefined (by decide) hx (by decide +kernel)
  · have hx := gap16381 (far q hq) (ok q hq) (shape q hq) hd
    exact unrefined (by decide) (hx.resolve_left (Finset.notMem_empty _)) (by decide +kernel)
  · have hx := gap78607 (far q hq) (ok q hq) (shape q hq) hd
    exact unrefined (by decide) (hx.resolve_left (Finset.notMem_empty _)) (by decide +kernel)
  · have hx := gap131071 (far q hq) (ok q hq) (shape q hq) hd
    exact unrefined (by decide) (hx.resolve_left (Finset.notMem_empty _)) (by decide +kernel)
  · have hx := gap13933 (far q hq) (ok q hq) (shape q hq) hd
    exact unrefined (by decide) (hx.resolve_left (Finset.notMem_empty _)) (by decide +kernel)
  · have hx := gap17419 (far q hq) (ok q hq) (shape q hq) hd
    exact unrefined (by decide) (hx.resolve_left (Finset.notMem_empty _)) (by decide +kernel)
  · have hx := gap18223 (far q hq) (ok q hq) (shape q hq) hd
    exact unrefined (by decide) (hx.resolve_left (Finset.notMem_empty _)) (by decide +kernel)

private abbrev S5119 : Finset ℕ := {8191,78607,131071}
private def floor5119 (j : ℕ) : ℕ := if j = 0 then 524287 else 1048575
private def slotCost (d : ℕ) : ℚ :=
  if d = 5 then ppm 204 else if d = 13 then ppm 142 else if d = 67 then ppm 92 else ppm 81

private theorem charge5119 {q d : ℕ} (large : 5119 ≤ q) (ok : shellValid q)
    (shape : shellForm q) (ne : q ≠ 6967) (upper : W5119 q ≤ bw q)
    (hd : d ∈ ({5,13,67,6967} : Finset ℕ)) (dv : d ∣ q + 1) : W5119 q ≤ slotCost d := by
  have generic {t : ℕ} (ht : 2 ≤ t) (hq : t ≤ q) (num : bw t ≤ slotCost d) :=
    (upper.trans (B_anti ht hq)).trans num
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · rcases gap5 large ok shape dv with hit | ht
    · exact (by decide +kernel : ∀ r ∈ ({5119,5779,8839} : Finset ℕ), W5119 r ≤ slotCost 5) q hit
    · exact generic (by decide) ht (by decide +kernel)
  · rcases gap13 large ok shape dv with hit | ht
    · exact (by decide +kernel : ∀ r ∈ ({6967,8839} : Finset ℕ), r ≠ 6967 → W5119 r ≤ slotCost 13) q hit ne
    · exact generic (by decide) ht (by decide +kernel)
  · rcases gap67 large ok shape dv with hit | ht
    · exact (by decide +kernel : ∀ r ∈ ({6967,17419,18223} : Finset ℕ), r ≠ 6967 → W5119 r ≤ slotCost 67) q hit ne
    · exact generic (by decide) ht (by decide +kernel)
  · rcases gap6967 large ok shape dv with hit | ht
    · exact (by decide +kernel : ∀ r ∈ ({13933} : Finset ℕ), W5119 r ≤ slotCost 6967) q hit
    · exact generic (by decide) ht (by decide +kernel)

private theorem underweight5119 {a e : ℕ} {P C D : Finset ℕ} {R : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : 20 ≤ a) (he : 6 ≤ e) (core : C ⊆ P) (balance : R * ∏ p ∈ C, atom p = 2)
    (available : ∀ p ∈ P \ C, ∀ c ∈ C, c ∣ p + 1 → c ∈ D)
    (far : ∀ p ∈ P \ C, 5119 ≤ p) (ok : ∀ p ∈ P \ C, shellValid p)
    (shape : ∀ p ∈ P \ C, shellForm p) (ne : ∀ p ∈ P \ C, p ≠ 6967)
    (labels : D ⊆ ({5,13,67,6967} : Finset ℕ))
    (numerical : (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (17 : ℚ) ^ 6) *
      (((∏ p ∈ S5119, W5119 p) *
      ((∏ j ∈ Finset.range 5, (((floor5119 j : ℕ) : ℚ) + 1) / (((floor5119 j : ℕ) : ℚ) - 3)) *
      ((17 : ℚ) ^ 5 / (17 ^ 5 - 3)))) * (∏ d ∈ D, slotCost d)) < R) : False := by
  have eq := residual_eq hP E core balance
  obtain ⟨base,upper,step⟩ := path_weights5119 (fun p hp => hP p (Finset.mem_sdiff.mp hp).1) far ok shape
  have weight := residual_weight_slots (H := S5119) W5119 (by decide +kernel) hP E available
    base upper step slotCost
    (fun d hd => (by decide +kernel : ∀ d ∈ ({5,13,67,6967} : Finset ℕ), 1 ≤ slotCost d) d (labels hd))
    (fun p hp d hd dvd => charge5119 (far p hp) (ok p hp) (shape p hp) (ne p hp) (upper p hp) (labels hd) dvd)
    (l := 5) (by decide) floor5119
    (by intro j hj; interval_cases j <;> decide)
    (fun p hp nex k j hj eq => fiber_floor_ex (t := 5118) (l := 5) (H := S5119)
      {2,3,7,13,43,71,79,167,179,223} (by intro j hj; interval_cases j <;> decide)
      (by decide +kernel) (hP p (Finset.mem_sdiff.mp hp).1).1 (far p hp) nex hj eq)
  have pow2 : (2 : ℚ) ^ 20 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have pow17 : (17 : ℚ) ^ 6 ≤ 17 ^ e := pow_le_pow_right₀ (by norm_num) he
  have s2 := add_le_add_right (one_div_le_one_div_of_le (by positivity) pow2) 1
  have s17 := add_le_add_right (one_div_le_one_div_of_le (by positivity) pow17) 1
  have nn : (0 : ℚ) ≤ ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) :=
      Finset.prod_nonneg fun _ _ => by positivity
  have final := mul_le_mul (mul_le_mul s2 s17 (by positivity) (by positivity)) weight nn (by positivity)
  rw [eq] at final
  exact (not_lt_of_ge final) numerical

/-- Any repeated-17 balance with 3,5,7,13,67 has a residual prime strictly below 5119. -/
theorem exists_below_5119 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : 20 ≤ a) (he : 6 ≤ e) (core : C0 ⊆ P) :
    ∃ p ∈ P \ C0, p < 5119 := by
  by_contra! far
  obtain ⟨_, _, unique, _, _, sq, _⟩ := facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 17)) E
  have already {C : Finset ℕ} (sub : C ⊆ P) {q : ℕ} (hq : q ∈ P \ C) {c s : ℕ}
      (hs : s ∈ C) (pr : c.Prime) (h2 : c ≠ 2) (hz : c ∉ ({17} : Finset ℕ))
      (dv : c ∣ q + 1) (ds : c ∣ s + 1) : False := by
    have eq := unique c pr h2 hz q (Finset.mem_sdiff.mp hq).1 s (sub hs) dv ds
    exact (Finset.mem_sdiff.mp hq).2 (eq ▸ hs)
  have av0 (q : ℕ) (hq : q ∈ P \ C0) (c : ℕ) (hc : c ∈ C0) (dv : c ∣ q + 1) : c ∈ D0 := by
    simp only [C0, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact (already core hq (s := 5) (by decide) (by decide) (by decide) (by decide) dv (by decide)).elim
    · decide
    · exact (already core hq (s := 13) (by decide) (by decide) (by decide) (by decide) dv (by decide)).elim
    · decide
    · decide
  have valid (p : ℕ) (hp : p ∈ P \ C0) : shellValid p :=
    ⟨(hP p (Finset.mem_sdiff.mp hp).1).1,
      sq 5 (by decide) (by decide) (by decide) p (Finset.mem_sdiff.mp hp).1,
      sq 13 (by decide) (by decide) (by decide) p (Finset.mem_sdiff.mp hp).1,
      sq 67 (by decide) (by decide) (by decide) p (Finset.mem_sdiff.mp hp).1⟩
  have shape (p : ℕ) (hp : p ∈ P \ C0) : shellForm p :=
    fun _ hpos hk hd => small_cofactor_shape hP E far av0 hp hpos hk hd
  by_cases hit : 6967 ∈ P
  swap
  · exact underweight5119 (R := 4355 / 4352) hP E ha he core (by decide +kernel) av0 far valid shape
      (fun p hp eq => hit (eq ▸ (Finset.mem_sdiff.mp hp).1)) (by decide) (by decide +kernel)
  have csub : C1 ⊆ P := by
    intro p hp
    have all : p ∈ C0 ∨ p = 6967 := by
      simpa only [C1,C0,Finset.mem_insert,Finset.mem_singleton,or_assoc] using hp
    exact all.elim (fun p0 => core p0) (fun eq => eq ▸ hit)
  have incl {p : ℕ} (hp : p ∈ P \ C1) : p ∈ P \ C0 :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp).1, fun h => (Finset.mem_sdiff.mp hp).2 ((by decide : C0 ⊆ C1) h)⟩
  have av1 (q : ℕ) (hq : q ∈ P \ C1) (c : ℕ) (hc : c ∈ C1) (dv : c ∣ q + 1) : c ∈ D1 := by
    simp only [C1, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (already csub hq (s := 5) (by decide) (by decide) (by decide) (by decide) dv (by decide)).elim
    · decide
    · exact (already csub hq (s := 13) (by decide) (by decide) (by decide) (by decide) dv (by decide)).elim
    · exact (already csub hq (s := 6967) (by decide) (by decide) (by decide) (by decide) dv (by decide)).elim
    · exact (already csub hq (s := 6967) (by decide) (by decide) (by decide) (by decide) dv (by decide)).elim
    · decide
  exact underweight5119 (R := 4355 / 4352 * (6967 / 6968)) hP E ha he csub (by decide +kernel) av1
    (fun p hp => far p (incl hp)) (fun p hp => valid p (incl hp)) (fun p hp => shape p (incl hp))
    (fun p hp eq => (Finset.mem_sdiff.mp hp).2 (eq ▸ (by decide : 6967 ∈ C1)))
    (by decide) (by decide +kernel)

private abbrev core271 : Finset ℕ := {3,5,7,13}
private abbrev slots271 : Finset ℕ := {5,13}
private abbrev badChildren : Finset ℕ := {3,7,11,19,31,37,41,43,71,83}
private abbrev blocked (q : ℕ) : Prop :=
  (∃ d ∈ ({2,3,5,7,11,13,17,19,23,41} : Finset ℕ), 1 < d ∧ d < q ∧ d ∣ q) ∨ 25 ∣ q + 1 ∨ 169 ∣ q + 1 ∨ ∃ d ∈ badChildren, d ∣ q + 1
private abbrev simpleWeight (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private abbrev special271 : Finset ℕ := {271,541,577,1087,1153}
private def profileWeight (p : ℕ) : ℚ :=
  if p ∈ special271 then 1 + (if p = 271 then 6011 else if p = 541 then 2312
    else if p = 577 then 2690 else if p = 1087 then 1013 else 955) / (1000000 : ℚ)
  else simpleWeight p

private theorem cofactor_gap {q d t N : ℕ} {exc : Finset ℕ}
    (cap : t + 1 ≤ d * N) (table : ∀ k : Fin N, let u := d * k.val - 1
      271 ≤ u → u < t → u ∉ exc → blocked u)
    (large : 271 ≤ q) (ok : ¬blocked q) (dvd : d ∣ q + 1) : q ∈ exc ∨ t ≤ q := by
  by_contra! bad
  obtain ⟨k, hk⟩ := dvd
  have hkN : k < N := by
    by_contra! h
    have := Nat.mul_le_mul_left d h
    omega
  have eq : d * k - 1 = q := by omega
  have h := table ⟨k,hkN⟩
  dsimp only at h
  rw [eq] at h
  exact ok (h large bad.2 bad.1)

private theorem path_weights271 {Q : Finset ℕ}
    (pr : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (far : ∀ q ∈ Q, 271 ≤ q) (ok : ∀ q ∈ Q, ¬blocked q) :
    (∀ p ∈ Q, 1 + 1 / (p : ℚ) ≤ profileWeight p) ∧
    (∀ p ∈ Q, profileWeight p ≤ simpleWeight p) ∧
    (∀ p ∈ Q, ∀ q ∈ Q, p ∣ q + 1 →
      (1 + 1 / (p : ℚ)) * profileWeight q ≤ profileWeight p) := by
  have upper (p : ℕ) (hp : p ∈ Q) : profileWeight p ≤ simpleWeight p := by
    by_cases hs : p ∈ special271
    · exact (by decide +kernel : ∀ r ∈ special271, profileWeight r ≤ simpleWeight r) p hs
    · simp [profileWeight, hs]
  refine ⟨?_, upper, ?_⟩
  · intro p hp
    by_cases hs : p ∈ special271
    · exact (by decide +kernel : ∀ r ∈ special271, 1 + 1 / (r : ℚ) ≤ profileWeight r) p hs
    · simpa [profileWeight, hs] using one_add_le_B (pr p hp).1.two_le
  intro p hp q hq hd
  have unrefined {t : ℕ} (ht : 2 ≤ t) (hq' : t ≤ q)
      (ar : (1 + 1 / (p : ℚ)) * simpleWeight t ≤ profileWeight p) :
      (1 + 1 / (p : ℚ)) * profileWeight q ≤ profileWeight p :=
    (mul_le_mul_of_nonneg_left ((upper q hq).trans (B_anti ht hq')) (by positivity)).trans ar
  by_cases hs : p ∈ special271
  swap
  · rw [show profileWeight p = simpleWeight p by simp [profileWeight, hs]]
    exact (mul_le_mul_of_nonneg_left (upper q hq) (by positivity)).trans
      (B_step (pr p hp).1.two_le (two_mul_le (pr p hp).1 (pr p hp).2 (pr q hq).1 (pr q hq).2 hd))
  simp only [special271, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · rcases cofactor_gap (d := 271) (t := 1083) (N := 4) (exc := {541}) (by decide)
        (by decide +kernel) (far q hq) (ok q hq) hd with hx | hx
    · have eq := Finset.mem_singleton.mp hx
      subst q
      decide +kernel
    · exact unrefined (by decide) hx (by decide +kernel)
  · have hx := cofactor_gap (d := 541) (t := 4327) (N := 8) (exc := ∅) (by decide)
        (by decide +kernel) (far q hq) (ok q hq) hd
    exact unrefined (by decide) (hx.resolve_left (Finset.notMem_empty _)) (by decide +kernel)
  · rcases cofactor_gap (d := 577) (t := 2307) (N := 4) (exc := {1153}) (by decide)
        (by decide +kernel) (far q hq) (ok q hq) hd with hx | hx
    · have eq := Finset.mem_singleton.mp hx
      subst q
      decide +kernel
    · exact unrefined (by decide) hx (by decide +kernel)
  · have hx := cofactor_gap (d := 1087) (t := 21739) (N := 20) (exc := ∅) (by decide)
        (by decide +kernel) (far q hq) (ok q hq) hd
    exact unrefined (by decide) (hx.resolve_left (Finset.notMem_empty _)) (by decide +kernel)
  · have hx := cofactor_gap (d := 1153) (t := 23059) (N := 20) (exc := ∅) (by decide)
        (by decide +kernel) (far q hq) (ok q hq) hd
    exact unrefined (by decide) (hx.resolve_left (Finset.notMem_empty _)) (by decide +kernel)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 5000 in
/-- Removing 3,5,7,13 always leaves a prime below 271. -/
theorem exists_below_271 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : 20 ≤ a) (he : 4 ≤ e) (core : core271 ⊆ P) :
    ∃ p ∈ P \ core271, p < 271 := by
  by_contra! far
  let H : Finset ℕ := {271,577,1087,2311,8191}
  let b (j : ℕ) : ℕ := if j = 0 then 131071 else if j = 3 then 78607 else 1048575
  have eq := residual_eq hP E (C := core271) (R := 65 / 64) core (by decide +kernel)
  obtain ⟨close, _, unique, _, _, sq, _⟩ := facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 17)) E
  have available (p : ℕ) (hp : p ∈ P \ core271) (c : ℕ) (hc : c ∈ core271) (hd : c ∣ p + 1) :
      c ∈ slots271 := by
    have used {s : ℕ} (hs : s ∈ core271) (pc : c.Prime) (h2 : c ≠ 2)
        (h17 : c ∉ ({17} : Finset ℕ)) (ds : c ∣ s + 1) : c ∈ slots271 := by
      have eq := unique c pc h2 h17 p (Finset.mem_sdiff.mp hp).1 s (core hs) hd ds
      exact ((Finset.mem_sdiff.mp hp).2 (eq ▸ hs)).elim
    simp only [core271, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact used (s := 5) (by decide) (by decide) (by decide) (by decide) (by decide)
    · decide
    · exact used (s := 13) (by decide) (by decide) (by decide) (by decide) (by decide)
    · decide
  have ok (p : ℕ) (hp : p ∈ P \ core271) : ¬blocked p := by
    have hpP := (Finset.mem_sdiff.mp hp).1
    rintro (bad | d5 | d13 | ⟨c,hc,hd⟩)
    · exact composite_of_divisor bad (hP p hpP).1
    · exact sq 5 (by decide) (by decide) (by decide) p hpP d5
    · exact sq 13 (by decide) (by decide) (by decide) p hpP d13
    · obtain ⟨pc,h2,h17,small,unused⟩ := (by decide +kernel :
        ∀ r ∈ badChildren, r.Prime ∧ r ≠ 2 ∧ r ∉ ({17} : Finset ℕ) ∧ r < 271 ∧ r ∉ slots271) c hc
      have cp := close c pc h2 h17 p hpP hd
      by_cases inside : c ∈ core271
      · exact unused (available p hp c inside hd)
      · exact (Nat.not_lt_of_ge (far c (Finset.mem_sdiff.mpr ⟨cp,inside⟩))) small
  have mixed (p : ℕ) (hp : p ∈ P \ core271) (d : ℕ) (hd : d ∈ slots271) (dv : d ∣ p + 1) : 883 ≤ p := by
    simp only [slots271, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact (cofactor_gap (N := 177) (exc := ∅) (by decide) (by decide +kernel)
        (far p hp) (ok p hp) dv).resolve_left (Finset.notMem_empty _)
    · exact (cofactor_gap (N := 68) (exc := ∅) (by decide) (by decide +kernel)
        (far p hp) (ok p hp) dv).resolve_left (Finset.notMem_empty _)
  have hb (j : ℕ) (hj : j < 5) : 4 ≤ b j := by interval_cases j <;> decide
  have cap (j : ℕ) (hj : j < 5) : b j < 2 ^ 20 := by interval_cases j <;> decide
  have lo (p : ℕ) (hp : p ∈ P \ core271) (notH : p ∉ H) (k j : ℕ)
      (hj : j < 5) (shape : p + 1 = 2 ^ k * 17 ^ j) : b j ≤ p :=
    fiber_floor_ex (t := 270) (l := 5) (H := H) {2,3,7,13,19,23,43,71,79,167,179,223}
      cap (by decide +kernel) (hP p (Finset.mem_sdiff.mp hp).1).1 (far p hp) notH hj shape
  obtain ⟨base,upper,step⟩ := path_weights271 (fun p hp => hP p (Finset.mem_sdiff.mp hp).1) far ok
  have w := residual_weight_slots (H := H) profileWeight (by decide +kernel) hP E available
    base upper step (fun _ => simpleWeight 883) (by decide +kernel)
    (fun p hp d hd dvd => (upper p hp).trans (B_anti (by decide) (mixed p hp d hd dvd)))
    (l := 5) (by decide) b hb lo
  have pow2 : (2 : ℚ) ^ 20 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have pow17 : (17 : ℚ) ^ 4 ≤ 17 ^ e := pow_le_pow_right₀ (by norm_num) he
  have s2 := add_le_add_right (one_div_le_one_div_of_le (by positivity) pow2) 1
  have s17 := add_le_add_right (one_div_le_one_div_of_le (by positivity) pow17) 1
  have nn : (0 : ℚ) ≤ ∏ p ∈ P \ core271, (1 + 1 / (p : ℚ)) :=
      Finset.prod_nonneg fun _ _ => by positivity
  have final := mul_le_mul (mul_le_mul s2 s17 (by positivity) (by positivity)) w nn (by positivity)
  rw [eq] at final
  exact (not_lt_of_ge final) (by decide +kernel)

set_option maxHeartbeats 1600000 in
/-- A repeated-17 unitary-perfect number with components 5, 7 and 13 has a prime
outside the basic core below 271. If 67 also occurs, it has a prime outside
the enlarged core below 5119. -/
theorem residual_prime_witnesses {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (ha : 20 ≤ padicValNat 2 n) (he : 6 ≤ n.factorization 17)
    (h5n : 5 ∣ n) (h7n : 7 ∣ n) (h13n : 13 ∣ n) :
    (∃ p ∈ n.primeFactors, p ∉ ({2,3,5,7,13,17} : Finset ℕ) ∧ p < 271) ∧
    (67 ∣ n → ∃ p ∈ n.primeFactors,
      p ∉ ({2,3,5,7,13,17,67} : Finset ℕ) ∧ p < 5119) := by
  classical
  have prime17 : Nat.Prime 17 := by decide
  obtain ⟨h17n, simple⟩ := simple_of_unique_repeated hn.2.ne' hrep
  obtain ⟨hP, E⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨prime17, h17n, hn.2.ne'⟩) (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({17} : Finset ℕ))
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  change (2 ^ (padicValNat 2 n) + 1) * (1 + 17 ^ (n.factorization 17)) * ∏ p ∈ P, (p + 1) =
    2 ^ (padicValNat 2 n + 1) * 17 ^ (n.factorization 17) * ∏ p ∈ P, p at E
  have pf {p : ℕ} (hp : p ∈ P) : p ∈ n.primeFactors :=
    (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2
  have ne17 {p : ℕ} (hp : p ∈ P) : p ≠ 17 := by simpa using (Finset.mem_filter.mp hp).2
  have mem (p : ℕ) (pr : p.Prime) (h2 : p ≠ 2) (hz : p ≠ 17) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨pr, hd, hn.2.ne'⟩⟩,
      by simpa using hz⟩
  have h5 := mem 5 (by decide) (by decide) (by decide) h5n
  have h7 := mem 7 (by decide) (by decide) (by decide) h7n
  have h13 := mem 13 (by decide) (by decide) (by decide) h13n
  obtain ⟨close, _⟩ := facts hP (prime_dvd_prime_pow prime17) E
  have h3 := close 3 (by decide) (by decide) (by decide) 5 h5 (by decide)
  have core : ({3,5,7,13} : Finset ℕ) ⊆ P := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  constructor
  · obtain ⟨p, hp, ht⟩ := exists_below_271 hP E ha (by omega) core
    obtain ⟨hpP,hpC⟩ := Finset.mem_sdiff.mp hp
    refine ⟨p, pf hpP, ?_, ht⟩
    have nz := ne17 hpP
    have n2 := (hP p hpP).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpC ⊢
    omega
  · intro h67n
    have h67 := mem 67 (by decide) (by decide) (by decide) h67n
    have core' : C0 ⊆ P := by
      intro p hp
      simp only [C0, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
    obtain ⟨p, hp, ht⟩ := exists_below_5119 hP E ha he core'
    obtain ⟨hpP,hpC⟩ := Finset.mem_sdiff.mp hp
    refine ⟨p, pf hpP, ?_, ht⟩
    have nz := ne17 hpP
    have n2 := (hP p hpP).2
    simp only [C0, Finset.mem_insert, Finset.mem_singleton] at hpC ⊢
    omega

private theorem recover_balance {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (eq : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) * ∏ p ∈ P, atom p = 2) :
    (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p := by
  have cancel (x : ℚ) (hx : 0 < x) : (1 + 1 / x) * x = x + 1 := by
    field_simp
  have prod : (∏ p ∈ P, atom p) * ∏ p ∈ P, (p : ℚ) = ∏ p ∈ P, ((p : ℚ) + 1) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p hp => cancel p (by exact_mod_cast (hP p hp).1.pos)
  let x : ℚ := 2 ^ a
  let y : ℚ := 17 ^ e
  have calcQ : (x + 1) * (y + 1) * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 * x * y * ∏ p ∈ P, (p : ℚ) := by
    rw [← cancel x (by dsimp [x]; positivity), ← cancel y (by dsimp [y]; positivity), ← prod]
    change (1 + 1 / x) * (1 + 1 / y) * (∏ p ∈ P, atom p) = 2 at eq
    calc
      _ = ((1 + 1 / x) * (1 + 1 / y) * ∏ p ∈ P, atom p) * (x * y * ∏ p ∈ P, (p : ℚ)) := by ring
      _ = _ := by rw [eq]; ring
  dsimp [x,y] at calcQ
  rw [pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.add_comm 1]
  apply Nat.cast_injective (R := ℚ)
  push_cast
  exact calcQ

/-- The same cutoffs apply directly to the two exact residual equations of
proxical's PR #53794, even without any graph-closure hypotheses. -/
theorem residual_ratio_witness (with67 : Bool) {a e : ℕ} {S : Finset ℕ}
    (ha : 20 ≤ a) (he : 6 ≤ e)
    (hs : ∀ p ∈ S, p.Prime ∧ (if with67 then 1450 else 64) < p)
    (eq : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) * ∏ p ∈ S, atom p =
      (if with67 then 4355 / 4352 else 65 / 64)) :
    ∃ p ∈ S, p < (if with67 then 5119 else 271) := by
  classical
  let C : Finset ℕ := if with67 then C0 else core271
  let R : ℚ := if with67 then 4355 / 4352 else 65 / 64
  have low : ∀ p ∈ C, p ≤ (if with67 then 1450 else 64) := by cases with67 <;> decide +kernel
  have corePrime : ∀ p ∈ C, p.Prime ∧ p ≠ 2 := by cases with67 <;> decide +kernel
  have credit : R * (∏ p ∈ C, atom p) = 2 := by cases with67 <;> decide +kernel
  have sep : Disjoint S C := Finset.disjoint_left.mpr fun {p} hp cs =>
    (not_lt_of_ge (low p cs)) (hs p hp).2
  let P := S ∪ C
  have core : C ⊆ P := Finset.subset_union_right
  have all (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 := by
    rcases Finset.mem_union.mp hp with sp | cp
    · obtain ⟨pr,gt⟩ := hs p sp
      exact ⟨pr, by intro eq; subst p; cases with67 <;> norm_num at gt⟩
    · exact corePrime p cp
  have bal := recover_balance all (by
    change _ * (∏ p ∈ S ∪ C, atom p) = 2
    rw [Finset.prod_union sep, ← mul_assoc, eq]
    exact credit)
  have picked : ∃ p ∈ P \ C, p < (if with67 then 5119 else 271) := by
    cases with67
    · exact exists_below_271 all bal ha (by omega) core
    · exact exists_below_5119 all bal ha he core
  obtain ⟨p,hp,small⟩ := picked
  obtain ⟨pu,nc⟩ := Finset.mem_sdiff.mp hp
  exact ⟨p,(Finset.mem_union.mp pu).resolve_right nc,small⟩

end ResidualPrimeBounds

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max (4*A) (4*(Finset.Icc 1 ((B-1)/24)).lcm id),?_⟩
  intro n h rep he ha hc h7 h5 h13 gap gap67
  obtain ⟨m,eq,lt,lower,large⟩ := exponent_profile h rep ha hc h7 (Or.inl h5)
  by_cases prime : m.Prime
  · have w := large m 0 prime (by simp)
    simp only [Nat.zero_add,pow_one] at w
    obtain ⟨q,qp,_,hi,sp⟩ := hA n m h rep he ha hc h7 h5 h13 gap gap67 eq prime (lower m prime dvd_rfl) w
    have bound := Nat.le_of_dvd (show 0 < q-1 by have := qp.two_le; omega) sp
    exact (show padicValNat 2 n ≤ 4*A by omega).trans (le_max_left _ _)
  · have rp := Nat.minFac_prime (by omega : m ≠ 1)
    have rd := Nat.minFac_dvd m
    have rb := lower m.minFac rp rd
    obtain ⟨u,hu⟩ := rd
    have ne : u ≠ 1 := by intro e; rw [e,mul_one] at hu; exact prime (hu ▸ rp)
    have up := Nat.minFac_prime ne
    have ud := Nat.minFac_dvd u
    have um : u ∣ m := by rw [hu]; exact dvd_mul_left _ _
    have ub := lower u.minFac up (ud.trans um)
    have pos : 0 < u := Nat.pos_of_dvd_of_pos um (by omega)
    have u251 := ub.trans (Nat.le_of_dvd pos ud)
    have bound : 63001 ≤ m := hu ▸ Nat.mul_le_mul rb u251
    have caps := hB n m h rep he ha hc h7 h5 h13 gap gap67 eq prime bound lower large
    apply (exponent_bound_of_bounded_witnesses (B := B) eq ?_).2.trans (le_max_right _ _)
    intro r j rp div
    obtain ⟨q,qp,_,hi,sp⟩ := caps r j rp div
    exact ⟨q,qp.one_lt,hi,sp⟩

end
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R2
