import OMAStatements.S_oeis_a232898

namespace OMA.R_oeis_a232898_R1

/-- The sharper bound on the odd moduli. -/
def H1 : Prop := ∀ n r : ℕ, 1 < n → Odd n → r < n →
    ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ n^2+6 ∧ (Nat.centralBinom k+k)%n=r

/-- The sharper bound on the remaining even moduli, after removing the
three families handled by the carry constructions. -/
def H2 : Prop := ∀ n r : ℕ, 0 < n → Even n →
    (¬ ∃ e : ℕ, n=2^e) →
    (¬ ∃ e : ℕ, 6 ≤ e ∧ n=2^e*3) →
    (¬ ∃ e : ℕ, 20 ≤ e ∧ n=2^e*5) →
    r < n → ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ n^2+6 ∧ (Nat.centralBinom k+k)%n=r



open Finset
open scoped Function

section


private lemma count_carries (p k : ℕ) (hp : p.Prime) :
    (Nat.centralBinom k).factorization p =
      ((Ico 1 (Nat.log p (k+k)+1)).filter
        (fun i => p^i ≤ k%p^i + k%p^i)).card := by
  simpa only [Nat.centralBinom, two_mul] using
    (Nat.factorization_choose' (n := k) (k := k) hp (Nat.lt_succ_self _))

private lemma mod_near_end {A B k r : ℕ} (hAB : B ≤ A)
    (hr : r < B) (h : k+B ≡ r [MOD A]) : k%A = A-B+r := by
  have htarget : (A-B+r)+B ≡ r [MOD A] := by
    have eq : (A-B+r)+B = r+A := by omega
    rw [eq]
    exact Nat.ModEq.add_left r (Nat.modEq_zero_iff_dvd.mpr (dvd_refl A))
  have hcong := Nat.ModEq.add_right_cancel' B (h.trans htarget.symm)
  change k%A = (A-B+r)%A at hcong
  rwa [Nat.mod_eq_of_lt (show A-B+r<A by omega)] at hcong

/-- The factorization includes every index in any finite set of carries. -/
private lemma lower_carries {p k : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (hcarry : ∀ i ∈ S, 0 < i ∧ p^i ≤ k%p^i+k%p^i) :
    S.card ≤ (Nat.centralBinom k).factorization p := by
  rw [count_carries p k hp]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hip,hc⟩ := hcarry i hi
  have hle : p^i ≤ k+k :=
    hc.trans (Nat.add_le_add (Nat.mod_le _ _) (Nat.mod_le _ _))
  have hl : i ≤ Nat.log p (k+k) := Nat.le_log_of_pow_le hp.one_lt hle
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hip,by omega⟩,hc⟩

private lemma carry_from_block {p k e i r : ℕ} (hp : p.Prime) (hi : e+1 ≤ i)
    (hr : r < p^e) (hk : k+p^e ≡ r [MOD p^i]) :
    p^i ≤ k%p^i+k%p^i := by
  have lepi : 2*p^e ≤ p^i := calc
    2*p^e ≤ p*p^e := Nat.mul_le_mul_right _ hp.two_le
    _ = p^(e+1) := by ring
    _ ≤ p^i := Nat.pow_le_pow_right hp.pos hi
  rw [mod_near_end (by omega) hr hk]
  omega

private lemma local_block {p k e r : ℕ} (hp : p.Prime) (hr : r < p^e)
    (hk : k + p^e ≡ r [MOD p^(2*e)]) :
    p^e ∣ Nat.centralBinom k := by
  apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos k).ne').mpr
  rw [← show (Ico (e+1) (2*e+1)).card = e by simp; omega]
  apply lower_carries hp
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  exact ⟨by omega,carry_from_block hp hl hr
    (hk.of_dvd (pow_dvd_pow p (by omega : i ≤ 2*e)))⟩

private lemma modEq_primePowers {n a b : ℕ} (hn : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, a ≡ b [MOD p^(n.factorization p)]) : a ≡ b [MOD n] := by
  let s := fun p : ℕ => p^(n.factorization p)
  let L := n.primeFactors.toList
  have co : L.Pairwise (Nat.Coprime on s) := by
    apply List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList _)
    intro p hp q hq hpq
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors (by simpa [L] using hp))
      (Nat.prime_of_mem_primeFactors (by simpa [L] using hq)) hpq
  have eq : (L.map s).prod = n := by
    have hn' := Nat.prod_factorization_pow_eq_self hn
    rw [Nat.prod_factorization_eq_prod_primeFactors] at hn'
    simpa [L,s] using hn'
  rw [← eq]
  apply (Nat.modEq_list_map_prod_iff co).mpr
  intro p hp
  exact h p (by simpa [L] using hp)

/-- Unconditionally, n² is enough for every modulus. -/
theorem square_bound (n : ℕ) (hn : 0 < n) :
    ∀ r < n, ∃ k, 1 ≤ k ∧ k ≤ n^2 ∧ (Nat.centralBinom k+k)%n=r := by
  intro r hr
  by_cases h1 : n=1
  · subst n
    have : r = 0 := by omega
    subst r
    exact ⟨1,by decide,by decide,by decide⟩
  let B := fun p => p^(n.factorization p)
  let M := fun p => p^(2*n.factorization p)
  let T := fun p => (B p-1)*B p+r%B p
  have hpositive : ∀ p ∈ n.primeFactors, 0 < p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).pos
  have hM : ∀ p ∈ n.primeFactors, M p ≠ 0 := fun p hp => pow_ne_zero _ (hpositive p hp).ne'
  have hpair : Set.Pairwise (n.primeFactors : Set ℕ) (Nat.Coprime on M) := by
    intro p hp q hq hpq
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) hpq
  let c := Nat.chineseRemainderOfFinset T M n.primeFactors hM hpair
  let k := c.val
  have hk := c.prop
  have hbound : k < ∏ p ∈ n.primeFactors, M p :=
    Nat.chineseRemainderOfFinset_lt_prod T M hM hpair
  have K : k < n^2 := by
    have eq : (∏ p ∈ n.primeFactors, M p) = n^2 := by
      have hn' := Nat.prod_factorization_pow_eq_self hn.ne'
      rw [Nat.prod_factorization_eq_prod_primeFactors] at hn'
      calc
        (∏ p ∈ n.primeFactors, M p) = ∏ p ∈ n.primeFactors, (B p)^2 := by
          apply Finset.prod_congr rfl
          intro p _
          dsimp [M,B]
          rw [mul_comm 2,pow_mul]
        _ = (∏ p ∈ n.primeFactors, B p)^2 := by rw [Finset.prod_pow]
        _ = n^2 := congrArg (·^2) hn' 
    rw [eq] at hbound
    exact hbound
  have htarget (p : ℕ) (hp : p ∈ n.primeFactors) : k+B p ≡ r%B p [MOD M p] := by
    have bp : 0 < B p := pow_pos (hpositive p hp) _
    have e : T p + B p = M p + r%B p := by
      have e : (B p-1)+1=B p := by omega
      have eM : M p = B p*B p := by dsimp [M,B]; rw [two_mul,pow_add]
      rw [eM]
      dsimp [T]
      nlinarith [congrArg (· * B p) e]
    have ht := (hk p hp).add_right (B p)
    rw [e] at ht
    exact ht.trans (by simp [Nat.ModEq])
  have hloc (p : ℕ) (hp : p ∈ n.primeFactors) : B p ∣ Nat.centralBinom k :=
    local_block (Nat.prime_of_mem_primeFactors hp) (Nat.mod_lt _ (pow_pos (hpositive p hp) _))
      (htarget p hp)
  have hpos : 0 < k := by
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 from h1)
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.ne'⟩
    have hd := hloc p hmem
    have hf : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa using hmem))
    have hB : 1 < B p := one_lt_pow₀ hp.one_lt hf.ne'
    by_contra! h
    have he : k=0 := by omega
    rw [he] at hd
    have hle := Nat.le_of_dvd (by decide : 0 < Nat.centralBinom 0) hd
    change B p ≤ 1 at hle
    omega
  refine ⟨k, hpos, K.le, ?_⟩
  have c : Nat.centralBinom k+k ≡ r [MOD n] := by
    apply modEq_primePowers hn.ne'
    intro p hp
    have bp : 0 < B p := pow_pos (hpositive p hp) _
    have hb : B p ∣ M p := pow_dvd_pow _ (by omega)
    have hk' := (htarget p hp).of_dvd hb
    have e : k ≡ r [MOD B p] := by simpa [Nat.ModEq] using hk'
    have hc : Nat.centralBinom k ≡ 0 [MOD B p] := Nat.modEq_zero_iff_dvd.mpr (hloc p hp)
    simpa using hc.add e
  change (Nat.centralBinom k+k)%n = r%n at c
  rwa [Nat.mod_eq_of_lt hr] at c

private lemma binary_window (e d r : ℕ) :
    (2^d-1)*2^e+r+2^e = 2^(e+d)+r := by
  have hp : 0 < (2:ℕ)^d := by positivity
  have he : 2^d-1+1=2^d := by omega
  calc
    (2^d-1)*2^e+r+2^e = (2^d-1+1)*2^e+r := by rw [Nat.add_mul]; omega
    _ = 2^(e+d)+r := by rw [he,pow_add,mul_comm (2^e)]

private lemma binary_block_carry {e d r i : ℕ} (hr : r < 2^e) (hl : e < i) (hi : i ≤ e+d) :
    2^i ≤ ((2^d-1)*2^e+r)%2^i + ((2^d-1)*2^e+r)%2^i := by
  apply carry_from_block (p := 2) (e := e) (by decide) (by omega) hr
  rw [binary_window]
  have hd := pow_dvd_pow (2:ℕ) hi
  simpa [add_comm] using (Nat.modEq_zero_iff_dvd.mpr hd).add_left r

private lemma binary_run (e d : ℕ) :
    (Nat.centralBinom ((2^d-1)*2^e)).factorization 2 = d := by
  let k := (2^d-1)*2^e
  rw [count_carries 2 k (by decide)]
  have hset : (Ico 1 (Nat.log 2 (k+k)+1)).filter (fun i => 2^i ≤ k%2^i+k%2^i) =
      Ico (e+1) (e+d+1) := by
    ext i
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨_,hc⟩
      have he : e < i := by
        by_contra! h
        have hz : k % 2^i = 0 := Nat.mod_eq_zero_of_dvd
          (dvd_mul_of_dvd_right (pow_dvd_pow 2 h) _)
        rw [hz] at hc
        have hp : 0 < (2:ℕ)^i := by positivity
        omega
      have hd : i ≤ e+d := by
        by_contra! hh
        have hb : k < 2^(e+d) := by
          have h := binary_window e d 0
          have hp : 0 < (2:ℕ)^e := by positivity
          dsimp [k]
          omega
        have h2 : 2^(e+d+1) ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ] at h2
        have hle := hc.trans (Nat.add_le_add (Nat.mod_le k (2^i)) (Nat.mod_le k (2^i)))
        omega
      omega
    · rintro ⟨hl,hi⟩
      have hpos : 0 < (2:ℕ)^e := by positivity
      have hc : 2^i ≤ k%2^i + k%2^i := by
        simpa [k] using binary_block_carry (e:=e) (d:=d) (r:=0) (i:=i) hpos (by omega) (by omega)
      have hle := hc.trans (Nat.add_le_add (Nat.mod_le k (2^i)) (Nat.mod_le k (2^i)))
      have hn := Nat.le_log_of_pow_le (by decide : 1 < 2) hle
      exact ⟨⟨by omega,by omega⟩,hc⟩
  rw [hset]
  simp

private lemma binary_nonzero {e r : ℕ} (he : 0 < e) (hr0 : 0 < r) (hr : r < 2^e) :
    2^e ∣ Nat.centralBinom ((2^(e-1)-1)*2^e+r) := by
  let d := e-1
  let k := (2^d-1)*2^e+r
  let j := Nat.log 2 r+1
  have hj : j ≤ e := by
    dsimp [j]; have h := Nat.log_lt_of_lt_pow hr0.ne' hr; omega
  have hpos : 0 < j := by dsimp [j]; omega
  have hR : r < 2^j := Nat.lt_pow_succ_log_self (by decide) _
  have hhalf : 2^j ≤ r+r := by
    have hlog := Nat.pow_log_le_self 2 hr0.ne'
    dsimp [j]
    rw [pow_succ]
    omega
  let S := insert j (Ico (e+1) (e+d+1))
  have hcard : S.card = e := by
    dsimp [S]
    rw [card_insert_of_notMem (by simp; omega)]
    simp
    omega
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_pos k).ne').mpr
  rw [← hcard]
  apply lower_carries Nat.prime_two
  intro i hi
  rcases mem_insert.mp hi with rfl | hi
  · have hmod : k%2^j = r := by
      have h := pow_dvd_pow (2:ℕ) hj
      have hh := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h (2^d-1))).add_right r
      change k%2^j = (0+r)%2^j at hh
      simpa [Nat.mod_eq_of_lt hR] using hh
    exact ⟨hpos,by rwa [hmod]⟩
  · have hh := mem_Ico.mp hi
    exact ⟨by omega,binary_block_carry hr (by omega) (by omega)⟩

private lemma binary_zero (d : ℕ) :
    (Nat.centralBinom ((2^(d+1)-1)*2^(d+1))+(2^(d+1)-1)*2^(d+1))%2^(d+2)=0 := by
  let B := 2^(d+1)
  let k := (B-1)*B
  have hB : 0 < B := by dsimp [B]; positivity
  have hB2 : 2 ≤ B := by
    dsimp [B]
    rw [pow_succ]
    have h : 0 < (2:ℕ)^d := by positivity
    omega
  have val : (Nat.centralBinom k).factorization 2 = d+1 := binary_run (d+1) (d+1)
  obtain ⟨u,hu⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization
    (Nat.centralBinom_pos k).ne').mpr val.ge
  have hno : ¬ 2^(d+2) ∣ Nat.centralBinom k := by
    intro h
    have h' := (Nat.prime_two.pow_dvd_iff_le_factorization
      (Nat.centralBinom_pos k).ne').mp h
    omega
  have hodd : u%2=1 := by
    by_contra! h
    apply hno
    obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero (show u%2=0 by omega)
    refine ⟨v,?_⟩
    rw [hu,hv,show d+2=(d+1)+1 by omega,pow_succ]
    ring
  have hOdd : Even (u+(B-1)) := by
    have hb : B %2=0 := Nat.mod_eq_zero_of_dvd (by dsimp [B]; exact dvd_pow_self _ (by omega))
    rw [Nat.even_iff]
    rw [Nat.add_mod]
    omega
  obtain ⟨v,hv⟩ := hOdd
  apply Nat.mod_eq_zero_of_dvd
  refine ⟨v,?_⟩
  change Nat.centralBinom k+k = 2^(d+2)*v
  rw [hu,show d+2=(d+1)+1 by omega,pow_succ]
  change B*u+(B-1)*B = B*2*v
  linear_combination B*hv

private lemma binary_residue {e r : ℕ} (he : 0 < e) (hr0 : 0 < r) (hr : r < 2^e) :
    let k := (2^(e-1)-1)*2^e+r
    1 ≤ k ∧ k ≤ 2^(e-1)*2^e ∧ (Nat.centralBinom k+k)%2^e=r := by
  let k := (2^(e-1)-1)*2^e+r
  have hpos : 0 < (2:ℕ)^(e-1) := by positivity
  have hk : k+2^e = 2^(e-1)*2^e+r := by
    have h := binary_window e (e-1) r
    rw [pow_add,mul_comm (2^e)] at h
    exact h
  have hdiv := binary_nonzero he hr0 hr
  have e₀ : k ≡ r [MOD (2^e)] := by simp [k,Nat.ModEq]
  have e₁ : Nat.centralBinom k ≡ 0 [MOD (2^e)] := Nat.modEq_zero_iff_dvd.mpr hdiv
  have hsum : (Nat.centralBinom k+k)%(2^e) = r%(2^e) := by simpa only [Nat.ModEq,zero_add] using e₁.add e₀
  refine ⟨by omega,by omega,hsum.trans (Nat.mod_eq_of_lt hr)⟩

theorem pow_two_bound (e : ℕ) :
    ∃ m : ℕ, 0 < m ∧ 2*m ≤ (2^e)^2+6 ∧ ∀ r < 2^e,
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (Nat.centralBinom k+k)%2^e=r := by
  rcases e with _ | _ | d
  · refine ⟨1,by decide,by decide,?_⟩
    intro r hr
    have : r=0 := by omega
    subst r
    exact ⟨1,by decide,by decide,by decide⟩
  · refine ⟨2,by decide,by decide,?_⟩
    intro r hr
    interval_cases r
    · exact ⟨2,by decide,by decide,by decide⟩
    · exact ⟨1,by decide,by decide,by decide⟩
  · let e := d+2
    let B := 2^(d+1)
    have hB : 0 < B := by dsimp [B]; positivity
    have hB2 : 2 ≤ B := by
      dsimp [B]
      rw [pow_succ]
      have h : 0 < (2:ℕ)^d := by positivity
      omega
    have hB_eq : (2:ℕ)^e = 2*B := by dsimp [e,B]; ring
    refine ⟨B*2^e,by positivity,?_,?_⟩
    · change 2*(B*2^e) ≤ (2^e)^2+6
      rw [hB_eq]
      nlinarith
    · intro r hr
      change r<2^e at hr
      by_cases hr0 : r=0
      · subst r
        refine ⟨(B-1)*B, Nat.mul_pos (by omega) hB,?_,binary_zero d⟩
        rw [hB_eq]
        exact Nat.mul_le_mul (by omega) (by omega)
      · have h := binary_residue (e := e) (r := r) (by dsimp [e]; omega) (Nat.pos_of_ne_zero hr0) hr
        simpa [e,B,show d+2-1=d+1 by omega] using
          (show ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2^(e-1)*2^e ∧ (Nat.centralBinom k+k)%2^e=r from ⟨_,h⟩)

/-- Removing one high bit and setting a still higher bit preserves the carry
count, while allowing control of the residue modulo an odd number. -/
private lemma punctured {e r t c : ℕ} (hr : r < 2^e) (ht : t < e)
    (hc : c=1 ∨ c=2) :
    let B := 2^e
    let k := (c*B+(B-1-2^t))*B+r
    2^e ∣ Nat.centralBinom k := by
  let B := 2^e
  let A := (2^t+1)*B
  let k := (c*B+(B-1-2^t))*B+r
  have hb : 0 < B := by dsimp [B]; positivity
  have hpt : 0 < (2:ℕ)^t := by positivity
  have hAB : B ≤ A := by
    dsimp [A]
    simpa using Nat.mul_le_mul_right B (show 1 ≤ 2^t+1 by omega)
  have hB' : 2^t+1 ≤ B := Nat.succ_le_of_lt (Nat.pow_lt_pow_right (by decide) ht)
  have hA' : A ≤ B^2 := by
    dsimp [A]
    rw [pow_two]
    exact Nat.mul_le_mul_right B hB'
  have eK : k + A = (c+1)*B^2+r := by
    have et : (B-1-2^t)+(2^t+1)=B := by omega
    dsimp [k,A]
    calc
      (c*B+(B-1-2^t))*B+r+(2^t+1)*B =
          (c*B+((B-1-2^t)+(2^t+1)))*B+r := by ring
      _ = _ := by rw [et]; ring
  have hlarge : c*B^2 ≤ k := by nlinarith
  have hsmall : k < (c+1)*B^2 := by omega
  have hbq : (2:ℕ)^(2*e) = B^2 := by dsimp [B]; rw [mul_comm 2,pow_mul]
  let I := Ico (e+1) (2*e+1)
  let S := insert (2*e+c) (I.erase (e+t+1))
  have hcard : S.card = e := by
    have hin : e+t+1 ∈ I := by dsimp [I]; simp; omega
    have hout : 2*e+c ∉ I.erase (e+t+1) := by
      intro h
      have h := Finset.mem_erase.mp h
      have hb := mem_Ico.mp h.2
      rcases hc with rfl | rfl <;> omega
    dsimp [S]
    rw [card_insert_of_notMem hout,card_erase_of_mem hin]
    dsimp [I]
    rw [Nat.card_Ico]
    omega
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_pos k).ne').mpr
  rw [← hcard]
  apply lower_carries Nat.prime_two
  intro i hi
  rcases mem_insert.mp hi with rfl | hi
  · have e : (2:ℕ)^(2*e+c)=2^c*B^2 := by rw [pow_add,hbq,mul_comm]
    have hc₁ : 0 < c := by rcases hc with rfl | rfl <;> decide
    have hc₂ : 2^c ≤ 2*c := by rcases hc with rfl | rfl <;> decide
    have hc₃ : c+1 ≤ 2^c := by rcases hc with rfl | rfl <;> decide
    have hA := Nat.mul_le_mul_right (B^2) hc₂
    have hB := Nat.mul_le_mul_right (B^2) hc₃
    refine ⟨by omega,?_⟩
    rw [e,Nat.mod_eq_of_lt (hsmall.trans_le hB)]
    nlinarith
  · obtain ⟨hneq,hi⟩ := mem_erase.mp hi
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    have hQ : (2:ℕ)^i ∣ (c+1)*B^2 :=
      dvd_mul_of_dvd_right (hbq ▸ pow_dvd_pow 2 (by omega : i ≤ 2*e)) _
    have hcong : k+A ≡ r [MOD 2^i] := by
      rw [eK]
      simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hQ).add_right r
    refine ⟨by omega,?_⟩
    by_cases hlow : i ≤ e+t
    · have hd : (2:ℕ)^i ∣ 2^t*B := by dsimp [B]; rw [← pow_add]; exact pow_dvd_pow _ (by omega)
      have eA : A = B+2^t*B := by dsimp [A]; ring
      rw [eA,← add_assoc] at hcong
      have he := (Nat.modEq_zero_iff_dvd.mpr hd).add_left (k+B)
      have key : k+B ≡ r [MOD 2^i] := by simpa [add_zero] using he.symm.trans hcong
      exact carry_from_block Nat.prime_two (by omega) hr key
    · have hle : 2*(2^t+1) ≤ (2:ℕ)^(i-e) := by
        have he : (2:ℕ)^t+1 ≤ 2^(t+1) := by rw [pow_succ]; omega
        calc
          2*(2^t+1) ≤ 2*2^(t+1) := Nat.mul_le_mul_left _ he
          _ = 2^(t+2) := by ring
          _ ≤ 2^(i-e) := Nat.pow_le_pow_right (by decide) (by omega)
      have hQ2 : 2*A ≤ 2^i := by
        have h := Nat.mul_le_mul_right B hle
        dsimp [B,A] at *
        rw [← pow_add,show i-e+e=i by omega, mul_assoc] at h
        exact h
      have eq := mod_near_end (by omega : A≤2^i) (hr.trans_le hAB) hcong
      rw [eq]
      omega

private lemma mixed_bound (q e W : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) (hW : W ≤ e)
    (hwheel : ∀ b z : ZMod (q^2), ¬ q ∣ b.val →
      ∃ c : Fin 2, ∃ t : Fin W, (c.val : ZMod (q^2))*b^2 - b*2^t.val = z) :
    ∃ m : ℕ, 0 < m ∧ 2*m ≤ (2^e*q)^2+6 ∧ ∀ r < 2^e*q,
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (Nat.centralBinom k+k)%(2^e*q)=r := by
  let B := 2^e
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨3*B^2, by positivity, ?_, ?_⟩
  · change 2*(3*B^2) ≤ (B*q)^2+6
    rw [mul_pow]
    have hh : 6 ≤ q^2 := by nlinarith
    have h := Nat.mul_le_mul_left (B^2) hh
    nlinarith
  intro r hr
  let R := r%B
  let U := (q-1)*q + r%q
  let Z := ZMod (q^2)
  let b : Z := (B : Z)
  let z : Z := (U : Z) - (2*b^2-b+(R:Z))
  have hcop : Nat.Coprime B q := by
    exact (Nat.coprime_two_left.mpr (hq.odd_of_ne_two (by omega))).pow_left e
  have hqd : ¬ q ∣ b.val := by
    have hval : b.val = B%(q^2) := ZMod.val_natCast _ _
    rw [hval,Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by decide : 2 ≠ 0))]
    intro h
    exact (hq.coprime_iff_not_dvd.mp hcop.symm) (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨c,t,hev⟩ := hwheel b z hqd
  have ht : t.val < e := t.isLt.trans_le hW
  let g := c.val+1
  have hg : g=1 ∨ g=2 := by
    have hc := c.isLt
    dsimp [g]
    omega
  let k := (g*B+(B-1-2^t.val))*B+R
  have hR : R < B := Nat.mod_lt _ hB
  have htB : 2^t.val < B := Nat.pow_lt_pow_right (by decide) ht
  have ht' : 2^t.val ≤ B-1 := by omega
  have htpos : 0 < (2:ℕ)^t.val := by positivity
  have pk : B*B ≤ k := by
    dsimp [k]
    have hl : B ≤ g*B := by
      simpa using Nat.mul_le_mul_right B (show 1 ≤ g by omega)
    exact (Nat.mul_le_mul_right _ (by omega : B ≤ g*B+(B-1-2^t.val))).trans (Nat.le_add_right _ _)
  have ku : k < 3*B^2 := by
    have hb1 : B-1-2^t.val+1 ≤ B := by omega
    have hl : (g*B+(B-1-2^t.val))+1 ≤ 3*B := by
      have hg' := Nat.mul_le_mul_right B (show g ≤ 2 by omega)
      omega
    have hl' := Nat.mul_le_mul_right B hl
    rw [Nat.add_mul] at hl'
    dsimp [k]
    rw [pow_two]
    nlinarith
  have zerob : B ∣ Nat.centralBinom k := punctured hR ht hg
  have modb : Nat.centralBinom k+k ≡ r [MOD B] := by
    have hk : k ≡ r [MOD B] := by simp [k,R,Nat.ModEq]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr zerob).add hk
  have hU : k ≡ U [MOD q^2] := by
    apply (ZMod.natCast_eq_natCast_iff k U (q^2)).mp
    change (k:Z) = (U:Z)
    have hnat : k+(2^t.val+1)*B = (c.val+2)*B^2+R := by
      have hlow : B-1-2^t.val+(2^t.val+1)=B := by omega
      dsimp [k,g]
      calc
        ((c.val+1)*B+(B-1-2^t.val))*B+R+(2^t.val+1)*B =
            ((c.val+1)*B+((B-1-2^t.val)+(2^t.val+1)))*B+R := by ring
        _ = _ := by rw [hlow]; ring
    have hcast := congrArg (Nat.castRingHom Z) hnat
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat] at hcast
    change (k:Z)+(2^t.val+1)*b = ((c.val:Z)+2)*b^2+(R:Z) at hcast
    dsimp [z] at hev
    linear_combination hcast+hev
  have hU' : U+q = q^2+r%q := by
    dsimp [U]
    have ht : q-1+1=q := by omega
    calc
      (q-1)*q+r%q+q = (q-1+1)*q+r%q := by rw [Nat.add_mul]; omega
      _ = _ := by rw [ht,pow_two]
  have hloc : k+q ≡ r%q [MOD q^2] := by
    have h := hU.add_right q
    rw [hU'] at h
    exact h.trans (by simp [Nat.ModEq])
  have zerop : q ∣ Nat.centralBinom k := by
    have hl : k+q^1 ≡ r%q [MOD q^(2*1)] := by simpa using hloc
    have hr' : r%q < q^1 := by simpa using Nat.mod_lt r hq.pos
    simpa using local_block hq hr' hl
  have modp : Nat.centralBinom k+k ≡ r [MOD q] := by
    have hk := hloc.of_dvd (dvd_pow_self q (by decide : 2 ≠ 0))
    have kq : k ≡ r [MOD q] := by simpa [Nat.ModEq] using hk
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr zerop).add kq
  have htotal := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨modb,modp⟩
  change (Nat.centralBinom k+k)%(B*q) = r%(B*q) at htotal
  refine ⟨k,by have h := Nat.mul_pos hB hB; omega,ku.le,?_⟩
  rwa [Nat.mod_eq_of_lt hr] at htotal

private lemma wheel_three : ∀ b z : ZMod 9, ¬ 3 ∣ b.val →
    ∃ c : Fin 2, ∃ t : Fin 6, (c.val : ZMod 9)*b^2 - b*2^t.val = z := by decide

private lemma wheel_five : ∀ b z : ZMod 25, ¬ 5 ∣ b.val →
    ∃ c : Fin 2, ∃ t : Fin 20, (c.val : ZMod 25)*b^2 - b*2^t.val = z := by decide

theorem three_pow_two_bound (e : ℕ) (he : 6 ≤ e) :
    ∃ m : ℕ, 0 < m ∧ 2*m ≤ (2^e*3)^2+6 ∧ ∀ r < 2^e*3,
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (Nat.centralBinom k+k)%(2^e*3)=r :=
  mixed_bound 3 e 6 (by decide) (by decide) he wheel_three

theorem five_pow_two_bound (e : ℕ) (he : 20 ≤ e) :
    ∃ m : ℕ, 0 < m ∧ 2*m ≤ (2^e*5)^2+6 ∧ ∀ r < 2^e*5,
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (Nat.centralBinom k+k)%(2^e*5)=r :=
  mixed_bound 5 e 20 (by decide) (by decide) he wheel_five


/-- The pointwise formulation is equivalent to coverage by the single
initial interval of the conjecture. -/
private lemma of_pointwise {n : ℕ} (h : ∀ r < n,
    ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ n^2+6 ∧ (Nat.centralBinom k+k)%n=r) :
    ∃ m : ℕ, 0 < m ∧ 2*m ≤ n^2+6 ∧ ∀ r < n,
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (Nat.centralBinom k+k)%n=r := by
  refine ⟨(n^2+6)/2,by omega,by omega,?_⟩
  intro r hr
  obtain ⟨k,hk,hb,hEq⟩ := h r hr
  exact ⟨k,hk,by omega,hEq⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a232898.main := by
  intro h1 h2 n hn
  by_cases hpow : ∃ e : ℕ, n=2^e
  · obtain ⟨e,rfl⟩ := hpow
    exact pow_two_bound e
  by_cases hthree : ∃ e : ℕ, 6 ≤ e ∧ n=2^e*3
  · obtain ⟨e,he,rfl⟩ := hthree
    exact three_pow_two_bound e he
  by_cases hfive : ∃ e : ℕ, 20 ≤ e ∧ n=2^e*5
  · obtain ⟨e,he,rfl⟩ := hfive
    exact five_pow_two_bound e he
  by_cases hodd : Odd n
  · have hn' : 1 < n := by
      by_contra! h
      exact hpow ⟨0,by omega⟩
    exact of_pointwise (fun r hr => h1 n r hn' hodd hr)
  · have heven : Even n := (Nat.even_or_odd n).resolve_right hodd
    exact of_pointwise (fun r hr => h2 n r hn heven hpow hthree hfive hr)

end
end OMA.R_oeis_a232898_R1
