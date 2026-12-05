import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H1_R1_H2_R1

/- The prime 1087 occurs once and has a compulsory simple successor donor.
   The balance equation and a finite sieve of its multiplier classify the
   first three possible donors. Each of these needs a second donor. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H1_R1_H2_R1_H3_R1

/- A small divisor of the candidate, or a forbidden prime of the multiplier,
certifies every rejected entry. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem sieve {k : ℕ} (small : k<372) :
    k=14 ∨ k=34 ∨ k=45 ∨
    (∃ d : ℕ, 1<d ∧ d<1087*(6*k+2)-1 ∧ d ∣ 1087*(6*k+2)-1) ∨
    ∃ d : ℕ, d.Prime ∧ ¬d ∣ 2*17*2487214660759*1087 ∧
      (d≤1087 ∨ d%3≠1) ∧ d ∣ 6*k+2 := by
  let cert : List ℕ := [
     41, 5, 7, 5, 59, 7, 5, 13, 17, 29, 19, 5, 7, 5, 0, 23, 5, 11, 5, 7,
     13, 5, 113, 31, 151, 17, 5, 89, 11, 19, 181, 5, 61, 7, 0, 79, 5, 7, 29, 11,
     7, 5, 17, 409, 7, 0, 5, 7, 19, 37, 11, 5, 191, 53, 7, 563, 5, 67, 137, 13,
     43, 5, 73, 59, 241, 7, 5, 19, 7, 13, 97, 5, 11, 463, 167, 7, 5, 23, 5, 7,
     179, 5, 7, 11, 227, 13, 5, 281, 389, 7, 127, 5, 277, 17, 11, 47, 5, 73, 13, 149,
     23, 5, 307, 7, 251, 11, 5, 7, 491, 499, 7, 5, 37, 839, 79, 173, 5, 7, 5, 83,
     557, 5, 59, 23, 7, 29, 5, 11, 433, 337, 23, 5, 349, 5, 13, 73, 5, 13, 7, 11,
     421, 5, 47, 19, 17, 7, 5, 31, 5, 11, 13, 5, 7, 5, 29, 607, 5, 59, 5, 7,
     11, 5, 19, 13, 41, 467, 5, 97, 5, 23, 7, 5, 1019, 7, 523, 151, 5, 7, 17, 929,
     7, 5, 11, 29, 7, 157, 5, 7, 5, 13, 653, 5, 23, 11, 7, 17, 5, 37, 5, 13,
     19, 5, 13, 229, 11, 41, 5, 311, 7, 31, 521, 5, 17, 487, 643, 7, 5, 127, 5, 19,
     661, 5, 7, 37, 257, 13, 5, 601, 13, 7, 691, 5, 43, 307, 19, 353, 5, 11, 19, 313,
     31, 5, 107, 7, 733, 359, 5, 599, 11, 1231, 7, 5, 773, 197, 13, 617, 5, 7, 67, 11,
     37, 5, 787, 17, 7, 53, 5, 13, 5, 101, 11, 5, 79, 5, 823, 43, 5, 13, 7, 673,
     13, 5, 7, 47, 23, 7, 5, 41, 5, 331, 283, 5, 7, 13, 89, 19, 5, 17, 5, 7,
     53, 5, 31, 11, 263, 241, 5, 23, 997, 29, 7, 5, 937, 7, 11, 11, 5, 7, 43, 13,
     7, 5, 967, 101, 7, 11, 5, 7, 29, 13, 23, 5, 13, 19, 7, 503, 5, 61, 71, 193,
     149, 5, 157, 5, 127, 13, 5, 11, 7, 107, 1051, 5, 19, 23, 73, 7, 5, 29, 11, 7,
     23, 5, 7, 131, 31, 17, 5, 19, 83, 7, 223, 5]
  have tab : ∀ i : Fin 372,
      let t := i.val
      let d := cert[t]!
      t=14 ∨ t=34 ∨ t=45 ∨
      (1<d ∧ d<1087*(6*t+2)-1 ∧ d ∣ 1087*(6*t+2)-1) ∨
      (d.Prime ∧ ¬d ∣ 2*17*2487214660759*1087 ∧
       (d≤1087 ∨ d%3≠1) ∧ d ∣ 6*t+2) := by decide +kernel
  rcases tab ⟨k,small⟩ with h|h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_,h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_,h⟩)))

private theorem classify {a e q k : ℕ} {T : Finset ℕ}
    (prime : ∀ r∈T, r.Prime ∧ r%3=1) (floor : ∀ r∈T, 1087<r)
    (balance : (2^a+1)*(17^e+1)*1088*(∏r∈T,(r+1))*4964982194176 =
      2^(a+1)*17^e*2487214660759*1087*(∏r∈T,r))
    (mem : q∈T) (shape : q+1=1087*(6*k+2)) :
    q=93481 ∨ q=223921 ∨ q=295663 ∨ 2428357≤q := by
  by_cases high : 372≤k
  · omega
  rcases sieve (by omega : k<372) with h|h|h|⟨d,lo,hi,dvd⟩|⟨d,pd,clean,bad,dvd⟩
  · omega
  · omega
  · omega
  · rw [show 1087*(6*k+2)-1=q by omega] at hi dvd
    have := (Nat.dvd_prime (prime q mem).1).mp dvd
    omega
  · exfalso
    have dd : d ∣ q+1 := shape ▸ (dvd_mul_of_dvd_right dvd 1087)
    have piece : d ∣ ∏r∈T,(r+1) := dd.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) mem)
    have rhs := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right piece ((2^a+1)*(17^e+1)*1088)) 4964982194176
    rw [balance] at rhs
    rcases pd.dvd_mul.mp rhs with rest|tail
    · rcases pd.dvd_mul.mp rest with mid|f
      · rcases pd.dvd_mul.mp mid with powers|c
        · rcases pd.dvd_mul.mp powers with two|sev
          · exact clean (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pd.dvd_of_dvd_pow two) 17) 2487214660759) 1087)
          · exact clean (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pd.dvd_of_dvd_pow sev) 2) 2487214660759) 1087)
        · exact clean (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right c (2*17)) 1087)
      · exact clean (dvd_mul_of_dvd_right f (2*17*2487214660759))
    · obtain ⟨r,hr,dr⟩ := (pd.prime.dvd_finsetProd_iff (fun t : ℕ => t)).mp tail
      have eq := (Nat.prime_dvd_prime_iff_eq pd (prime r hr).1).mp dr
      have := floor r hr
      have := (prime r hr).2
      omega

private theorem phase {b a q : ℕ} (div : q ∣ b^a+1) : (b : ZMod q)^a = -1 := by
  have z := (ZMod.natCast_eq_zero_iff (b^a+1) q).mpr div
  push_cast at z
  exact eq_neg_of_add_eq_zero_left z

private theorem power_certificate {b a q v : ℕ} (cert : b^a % q = v % q) : (b : ZMod q)^a = (v : ZMod q) := by
  rw [←Nat.cast_pow]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr cert

private theorem one_certificate {b a q : ℕ} (cert : b^a % q = 1 % q) : (b : ZMod q)^a = 1 := by
  simpa only [Nat.cast_one] using (power_certificate cert)

private theorem avoids {b a q d u : ℕ} (dexp : d∣a) (odd : Odd u)
    (fixed : (b : ZMod q)^(d*u)=1) (distinct : (-1 : ZMod q) ≠ 1) : ¬ q ∣ b^a+1 := by
  intro div
  have root := phase div
  obtain ⟨v,rfl⟩ := dexp
  apply distinct
  calc
    (-1 : ZMod q) = (-1)^u := odd.neg_one_pow.symm
    _ = ((b : ZMod q)^(d*v))^u := by rw [root]
    _ = ((b : ZMod q)^(d*u))^v := by rw [←pow_mul, ←pow_mul]; congr 1; ring
    _ = 1 := by rw [fixed,one_pow]

private theorem no_binary_223921 {a : ℕ} (no3 : ¬3∣a) : ¬223921 ∣ 2^a+1 := by
  intro div
  have root : (2 : ZMod 223921)^a = -1 := phase div
  let x := (2 : ZMod 223921)^37320
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have xv : x = (209955 : ZMod 223921) := power_certificate (v:=209955) (by decide +kernel)
  have order : orderOf x = 3 := by
    rw [xv]
    exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)
  have xa : x^a = 1 := by
    dsimp only [x]
    rw [←pow_mul, Nat.mul_comm, pow_mul, root]
    exact (show Even (37320 : ℕ) by decide).neg_one_pow
  exact no3 (order ▸ orderOf_dvd_of_pow_eq_one xa)

private theorem next_donor {a e q : ℕ} {T : Finset ℕ}
    (prime : ∀ r∈T, r.Prime) (floor : ∀ r∈T, 1087<r)
    (balance : (2^a+1)*(17^e+1)*1088*(∏r∈T,(r+1))*4964982194176 =
      2^(a+1)*17^e*2487214660759*1087*(∏r∈T,r))
    (mem : q∈T) (binary : ¬q∣2^a+1) (repeated : ¬q∣17^e+1)
    (fixed : ¬q∣1088) (coeff : ¬q∣4964982194176) :
    ∃ t ∈ T, q<t ∧ q∣t+1 := by
  have qp := prime q mem
  have prod : q ∣ ∏ r ∈ T, r := Finset.dvd_prod_of_mem (fun r : ℕ => r) mem
  have lhs := dvd_mul_of_dvd_right prod (2^(a+1)*17^e*2487214660759*1087)
  rw [←balance] at lhs
  rcases qp.dvd_mul.mp lhs with x|c
  · rcases qp.dvd_mul.mp x with y|tail
    · rcases qp.dvd_mul.mp y with z|f
      · exact False.elim ((qp.dvd_mul.mp z).elim binary repeated)
      · exact False.elim (fixed f)
    · obtain ⟨t,ht,dt⟩ := (qp.prime.dvd_finsetProd_iff (fun r : ℕ => r+1)).mp tail
      have small := Nat.le_of_dvd (by omega : 0<t+1) dt
      have oddQ := qp.odd_of_ne_two (by have := floor q mem; omega)
      have oddT := (prime t ht).odd_of_ne_two (by have := floor t ht; omega)
      have ne : q ≠ t := by
        rintro rfl
        have one : q ∣ 1 := (Nat.dvd_add_right (dvd_refl q)).mp dt
        have bound := Nat.le_of_dvd (by decide : 0<1) one
        have := floor q mem
        omega
      obtain ⟨u,hu⟩ := oddQ
      obtain ⟨v,hv⟩ := oddT
      exact ⟨t,ht,by omega,dt⟩
  · exact False.elim (coeff c)

def H1 : Prop :=
  ∃ B : ℕ, ∀ (a e : ℕ) (T : Finset ℕ),
    (let p : ℕ := 1087
     let U := insert p T
    16≤a ∧ a%8=4 ∧ ¬3∣a ∧ ¬17∣a ∧ 256≤e ∧ e%256=0 ∧
    (∀ q∈U, q.Prime ∧ q%3=1 ∧ q∉({3,7,11,13,31,43,61,67,103,127,271,541,15493}:Finset ℕ)) ∧
    (∀ q∈T, p<q) ∧
    (2^a+1)*(17^e+1)*(p+1)*(∏q∈T,(q+1))*4964982194176 =
      2^(a+1)*17^e*2487214660759*p*(∏q∈T,q) ∧
    a=34+padicValNat 2 (p+1)+(∑q∈T,padicValNat 2 (q+1)) ∧
    e=3+padicValNat 17 (p+1)+(∑q∈T,padicValNat 17 (q+1)) ∧
    (∀ c∈({43,67,103,541,15493}:Finset ℕ), ∃ r∈U, c∣r+1 ∧
      (if c=43 then 5503 else if c=67 then 2143 else if c=103 then 823 else if c=541 then 4327 else 1983103) ≤ r ∧
      (∀ q∈U, c∣q+1 → q=r)) ∧
    Odd (U.filter (fun r=>Odd (padicValNat 17 (r+1)))).card ∧
    (∀ r∈U, Odd (padicValNat 17 (r+1)) →
       r%4=3 ∧ ¬r∣2^a+1 ∧ ¬r∣17^e+1 ∧ ∃ q∈U, ∃ k : ℕ, q+1=r*(6*k+2))) →
    93481 ∈ T → (∃ t ∈ T, 93481 < t ∧ 93481 ∣ t+1) → (∑q∈T,padicValNat 2 (q+1)) ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ (a e : ℕ) (T : Finset ℕ),
    (let p : ℕ := 1087
     let U := insert p T
    16≤a ∧ a%8=4 ∧ ¬3∣a ∧ ¬17∣a ∧ 256≤e ∧ e%256=0 ∧
    (∀ q∈U, q.Prime ∧ q%3=1 ∧ q∉({3,7,11,13,31,43,61,67,103,127,271,541,15493}:Finset ℕ)) ∧
    (∀ q∈T, p<q) ∧
    (2^a+1)*(17^e+1)*(p+1)*(∏q∈T,(q+1))*4964982194176 =
      2^(a+1)*17^e*2487214660759*p*(∏q∈T,q) ∧
    a=34+padicValNat 2 (p+1)+(∑q∈T,padicValNat 2 (q+1)) ∧
    e=3+padicValNat 17 (p+1)+(∑q∈T,padicValNat 17 (q+1)) ∧
    (∀ c∈({43,67,103,541,15493}:Finset ℕ), ∃ r∈U, c∣r+1 ∧
      (if c=43 then 5503 else if c=67 then 2143 else if c=103 then 823 else if c=541 then 4327 else 1983103) ≤ r ∧
      (∀ q∈U, c∣q+1 → q=r)) ∧
    Odd (U.filter (fun r=>Odd (padicValNat 17 (r+1)))).card ∧
    (∀ r∈U, Odd (padicValNat 17 (r+1)) →
       r%4=3 ∧ ¬r∣2^a+1 ∧ ¬r∣17^e+1 ∧ ∃ q∈U, ∃ k : ℕ, q+1=r*(6*k+2))) →
    223921 ∈ T → (∃ t ∈ T, 223921 < t ∧ 223921 ∣ t+1) → (∑q∈T,padicValNat 2 (q+1)) ≤ B

def H3 : Prop :=
  ∃ B : ℕ, ∀ (a e : ℕ) (T : Finset ℕ),
    (let p : ℕ := 1087
     let U := insert p T
    16≤a ∧ a%8=4 ∧ ¬3∣a ∧ ¬17∣a ∧ 256≤e ∧ e%256=0 ∧
    (∀ q∈U, q.Prime ∧ q%3=1 ∧ q∉({3,7,11,13,31,43,61,67,103,127,271,541,15493}:Finset ℕ)) ∧
    (∀ q∈T, p<q) ∧
    (2^a+1)*(17^e+1)*(p+1)*(∏q∈T,(q+1))*4964982194176 =
      2^(a+1)*17^e*2487214660759*p*(∏q∈T,q) ∧
    a=34+padicValNat 2 (p+1)+(∑q∈T,padicValNat 2 (q+1)) ∧
    e=3+padicValNat 17 (p+1)+(∑q∈T,padicValNat 17 (q+1)) ∧
    (∀ c∈({43,67,103,541,15493}:Finset ℕ), ∃ r∈U, c∣r+1 ∧
      (if c=43 then 5503 else if c=67 then 2143 else if c=103 then 823 else if c=541 then 4327 else 1983103) ≤ r ∧
      (∀ q∈U, c∣q+1 → q=r)) ∧
    Odd (U.filter (fun r=>Odd (padicValNat 17 (r+1)))).card ∧
    (∀ r∈U, Odd (padicValNat 17 (r+1)) →
       r%4=3 ∧ ¬r∣2^a+1 ∧ ¬r∣17^e+1 ∧ ∃ q∈U, ∃ k : ℕ, q+1=r*(6*k+2))) →
    295663 ∈ T → (∃ t ∈ T, 295663 < t ∧ 295663 ∣ t+1) → (∑q∈T,padicValNat 2 (q+1)) ≤ B

def H4 : Prop :=
  ∃ B : ℕ, ∀ (a e : ℕ) (T : Finset ℕ),
    (let p : ℕ := 1087
     let U := insert p T
    16≤a ∧ a%8=4 ∧ ¬3∣a ∧ ¬17∣a ∧ 256≤e ∧ e%256=0 ∧
    (∀ q∈U, q.Prime ∧ q%3=1 ∧ q∉({3,7,11,13,31,43,61,67,103,127,271,541,15493}:Finset ℕ)) ∧
    (∀ q∈T, p<q) ∧
    (2^a+1)*(17^e+1)*(p+1)*(∏q∈T,(q+1))*4964982194176 =
      2^(a+1)*17^e*2487214660759*p*(∏q∈T,q) ∧
    a=34+padicValNat 2 (p+1)+(∑q∈T,padicValNat 2 (q+1)) ∧
    e=3+padicValNat 17 (p+1)+(∑q∈T,padicValNat 17 (q+1)) ∧
    (∀ c∈({43,67,103,541,15493}:Finset ℕ), ∃ r∈U, c∣r+1 ∧
      (if c=43 then 5503 else if c=67 then 2143 else if c=103 then 823 else if c=541 then 4327 else 1983103) ≤ r ∧
      (∀ q∈U, c∣q+1 → q=r)) ∧
    Odd (U.filter (fun r=>Odd (padicValNat 17 (r+1)))).card ∧
    (∀ r∈U, Odd (padicValNat 17 (r+1)) →
       r%4=3 ∧ ¬r∣2^a+1 ∧ ¬r∣17^e+1 ∧ ∃ q∈U, ∃ k : ℕ, q+1=r*(6*k+2))) →
    (∃ q ∈ T, 2428357 ≤ q ∧ ∃ k : ℕ, q+1 = 1087*(6*k+2)) → (∑q∈T,padicValNat 2 (q+1)) ≤ B

section

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H1_R1_H2_R1.H3 := by
  classical
  rintro ⟨B1,h1⟩ ⟨B2,h2⟩ ⟨B3,h3⟩ ⟨B4,h4⟩
  refine ⟨max (max B1 B2) (max B3 B4), ?_⟩
  intro a e T state
  obtain ⟨_,pa,no3,_,_,pe,pr,fl,bal,_,_,_,_,donors⟩ := (show _ from state)
  have prime (r : ℕ) (hr : r∈T) : r.Prime ∧ r%3=1 :=
    ⟨(pr r (Finset.mem_insert_of_mem hr)).1,(pr r (Finset.mem_insert_of_mem hr)).2.1⟩
  have lo : 17^1 ∣ 1088 := by decide
  have hi : ¬17^(1+1) ∣ 1088 := by decide
  have pp : Nat.Prime 17 := by decide
  have nz : (1088 : ℕ) ≠ 0 := by decide
  have v1 := (pp.pow_dvd_iff_le_factorization nz).mp lo
  have v2 := mt (pp.pow_dvd_iff_le_factorization nz).mpr hi
  rw [Nat.factorization_def _ pp] at v1 v2
  have ov : Odd (padicValNat 17 (1087+1)) := by
    change Odd (padicValNat 17 1088)
    have eq : padicValNat 17 1088 = 1 := by omega
    rw [eq]; decide
  obtain ⟨_,_,_,q,hq,k,sh⟩ := donors 1087 (Finset.mem_insert_self ..) ov
  have qt : q ∈ T := by
    rcases Finset.mem_insert.mp hq with h|h
    · omega
    · exact h
  have step (r : ℕ) (hr : r∈T) := @next_donor a e r T (fun t ht => (prime t ht).1) fl bal hr
  rcases classify prime fl bal qt sh with rfl|rfl|rfl|high
  · have binary : ¬93481 ∣ 2^a+1 := avoids (d:=4) (u:=3895) (by omega) (by decide) (one_certificate (by decide +kernel)) (by decide)
    have repeated : ¬93481 ∣ 17^e+1 := avoids (d:=4) (u:=11685) (by omega) (by decide) (one_certificate (by decide +kernel)) (by decide)
    have hh := h1 a e T state qt (step _ qt binary repeated (by decide) (by decide))
    omega
  · have binary := no_binary_223921 no3
    have repeated : ¬223921 ∣ 17^e+1 := avoids (d:=16) (u:=2799) (by omega) (by decide) (one_certificate (by decide +kernel)) (by decide)
    have hh := h2 a e T state qt (step _ qt binary repeated (by decide) (by decide))
    omega
  · have binary : ¬295663 ∣ 2^a+1 := avoids (d:=1) (u:=49277) (one_dvd _) (by decide) (one_certificate (by decide +kernel)) (by decide)
    have repeated : ¬295663 ∣ 17^e+1 := avoids (d:=1) (u:=147831) (one_dvd _) (by decide) (one_certificate (by decide +kernel)) (by decide)
    have hh := h3 a e T state qt (step _ qt binary repeated (by decide) (by decide))
    omega
  · have hh := h4 a e T state ⟨q,qt,high,k,sh⟩
    omega

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H1_R1_H2_R1_H3_R1
