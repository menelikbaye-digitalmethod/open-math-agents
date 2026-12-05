import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3

/-! Every sufficiently long high-jump chain has a long contiguous run in one
of two residue classes modulo 480. Away from the two terminal steps, the
residue modulo 5 can only decrease in the downward direction. A stationary
edge has residue 1 at both ends and shift exponent 1 modulo 4, or residue 3
at both ends and shift exponent 3 modulo 4. The middle residue 2 cannot
persist. If the two run bounds are A and B, the full bound is B+A+3.

Credit to @mattdorman for the chain-length target and to the sibling R1 for
the individual mod-3 and mod-5 shift constraints. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1

private theorem power15 (k : ℕ) : 2^k % 15 = 2^(k%4) % 15 := by
  have h : (2:ℕ)^4 ≡ 1 [MOD 15] := by decide
  have hh := (h.pow (k/4)).mul_right (2^(k%4))
  simpa only [←pow_mul,←pow_add,one_pow,one_mul,Nat.div_add_mod,Nat.ModEq] using hh

private theorem not_zero {p t : ℕ} (hp : p.Prime) (ht : t.Prime) (ne : p ≠ t) : p%t ≠ 0 := by
  intro h
  exact ne ((Nat.prime_dvd_prime_iff_eq ht hp).mp (Nat.dvd_of_mod_eq_zero h)).symm

private theorem next_nonzero {x y t k : ℕ} (hy : y.Prime) (ht : t.Prime) (t2 : t ≠ 2)
    (different : y ≠ t) (edge : 1+x=2^k*y) : (1+x)%t ≠ 0 := by
  intro h
  rw [edge] at h
  rcases ht.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h) with h|h
  · exact t2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp (ht.dvd_of_dvd_pow h))
  · exact different ((Nat.prime_dvd_prime_iff_eq ht hy).mp h).symm

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8000 in
private theorem table : ∀ q r : Fin 15, ∀ k : Fin 4,
    q.val % 3 = 1 → r.val % 3 = 1 →
    1 ≤ q.val % 5 → q.val % 5 ≤ 3 → 1 ≤ r.val % 5 → r.val % 5 ≤ 3 →
    (1+q.val)%15 = (2^k.val*r.val)%15 →
    r.val%5 ≤ q.val%5 ∧ (r.val%5 = q.val%5 →
      (q.val%5 = 1 ∧ k.val=1) ∨ (q.val%5=3 ∧ k.val=3)) := by decide +kernel

theorem monotone_step {q r s k l : ℕ} (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (qbig : 5<q) (rbig : 5<r) (s3 : s ≠ 3) (s5 : s ≠ 5)
    (qr : 1+q=2^k*r) (rs : 1+r=2^l*s) :
    q%3=1 ∧ r%3=1 ∧ 1 ≤ r%5 ∧ r%5 ≤ q%5 ∧ q%5 ≤ 3 ∧
      (r%5=q%5 → (q%5=1 ∧ k%4=1) ∨ (q%5=3 ∧ k%4=3)) := by
  have q3 := not_zero pq Nat.prime_three (by omega)
  have r3 := not_zero pr Nat.prime_three (by omega)
  have q5 := not_zero pq (by decide : Nat.Prime 5) (by omega)
  have r5 := not_zero pr (by decide : Nat.Prime 5) (by omega)
  have a3 := next_nonzero pr Nat.prime_three (by decide) (by omega) qr
  have b3 := next_nonzero ps Nat.prime_three (by decide) s3 rs
  have a5 := next_nonzero pr (by decide : Nat.Prime 5) (by decide) (by omega) qr
  have b5 := next_nonzero ps (by decide : Nat.Prime 5) (by decide) s5 rs
  have eq : (1+q%15)%15=(2^(k%4)*(r%15))%15 := by
    calc
      _ = (1+q)%15 := Nat.add_mod_mod ..
      _ = (2^k*r)%15 := congrArg (·%15) qr
      _ = _ := by simp only [Nat.mul_mod, power15 k, Nat.mod_mod]
  have qr3 : q%15%3=q%3 := Nat.mod_mod_of_dvd _ (by decide)
  have rr3 : r%15%3=r%3 := Nat.mod_mod_of_dvd _ (by decide)
  have qr5 : q%15%5=q%5 := Nat.mod_mod_of_dvd _ (by decide)
  have rr5 : r%15%5=r%5 := Nat.mod_mod_of_dvd _ (by decide)
  have h := table ⟨q%15,Nat.mod_lt _ (by decide)⟩ ⟨r%15,Nat.mod_lt _ (by decide)⟩
    ⟨k%4,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) eq
  dsimp only at h
  rw [qr5,rr5] at h
  exact ⟨by omega,by omega,by omega,h.1,by omega,h.2⟩


private theorem crt480 (q : ℕ) (h32 : 32 ∣ 1+q) (h3 : q%3=1) :
    (q%5=1 → q%480=31) ∧ (q%5=3 → q%480=223) := by
  have reduce3 : q%480%3=q%3 := Nat.mod_mod_of_dvd _ (by decide)
  have reduce5 : q%480%5=q%5 := Nat.mod_mod_of_dvd _ (by decide)
  have reduce32 : q%480%32=q%32 := Nat.mod_mod_of_dvd _ (by decide)
  have cert : ∀ t : Fin 480, t.val%32=31 → t.val%3=1 →
      (t.val%5=1 → t.val=31) ∧ (t.val%5=3 → t.val=223) := by decide +kernel
  have h := cert ⟨q%480, Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) (by dsimp; omega)
  simpa only [reduce5] using h

theorem extract_runs {A B : ℕ} (f : ℕ → ℕ)
    (prime : ∀ i ≤ B+A+3, (f i).Prime)
    (edges : ∀ i < B+A+3, 32 ∣ 1+f i ∧ ordCompl[2] (1+f i) = f (i+1)) :
    (∀ i < B, f i % 480 = 223 ∧ f (i+1) % 480 = 223 ∧ (1+f i).factorization 2 % 4 = 3) ∨
    (∀ i < A, f (B+1+i) % 480 = 31 ∧ f (B+1+i+1) % 480 = 31 ∧ (1+f (B+1+i)).factorization 2 % 4 = 1) := by
  have big {i} (hi : i<B+A+3) : 5 < f i := by
    have h := Nat.le_of_dvd (by omega : 0 < 1+f i) (edges i hi).1
    omega
  have edge {i} (hi : i<B+A+3) :
      1+f i = 2^((1+f i).factorization 2) * f (i+1) := by
    rw [←(edges i hi).2]
    exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  let z (i : ℕ) := f i % 5
  have step {i : ℕ} (hi : i ≤ B+A) :
      1 ≤ z (i+1) ∧ z (i+1) ≤ z i ∧ z i ≤ 3 ∧
      (z (i+1)=z i →
        (f i % 480 = 31 ∧ f (i+1)%480=31 ∧ (1+f i).factorization 2%4=1) ∨
        (f i % 480 = 223 ∧ f (i+1)%480=223 ∧ (1+f i).factorization 2%4=3)) := by
    have p := prime i (by omega)
    have r := prime (i+1) (by omega)
    have s := prime (i+2) (by omega)
    have bp := big (i:=i) (by omega)
    have br := big (i:=i+1) (by omega)
    have bs := big (i:=i+2) (by omega)
    have m := monotone_step p r s bp br (by omega) (by omega)
      (edge (i:=i) (by omega)) (edge (i:=i+1) (by omega))
    have qr := crt480 (f i) (edges i (by omega)).1 m.1
    have rr := crt480 (f (i+1)) (edges (i+1) (by omega)).1 m.2.1
    obtain ⟨_,_,lo,down,up,eq⟩ := m
    refine ⟨lo,down,up,?_⟩
    intro same
    change f (i+1)%5=f i%5 at same
    rcases eq same with ⟨v,k⟩|⟨v,k⟩
    · exact Or.inl ⟨qr.1 v,rr.1 (same.trans v),k⟩
    · exact Or.inr ⟨qr.2 v,rr.2 (same.trans v),k⟩
  have down {i j : ℕ} (hij : i ≤ j) (hj : j ≤ B+A+1) : z j ≤ z i := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j h ih => exact (step (i:=j) (by omega)).2.1.trans (ih (by omega))
  have residue31 {p : ℕ} (h : p%480=31) : p%5=1 := by
    rw [←Nat.mod_mod_of_dvd p (by decide : 5 ∣ 480), h]
  have residue223 {p : ℕ} (h : p%480=223) : p%5=3 := by
    rw [←Nat.mod_mod_of_dvd p (by decide : 5 ∣ 480), h]
  by_cases first : z B=3
  · left
    intro i hi
    have a := down (i:=i+1) (j:=B) (by omega) (by omega)
    have m := step (i:=i) (by omega)
    rcases m.2.2.2 (by omega) with bad|good
    · have h : z i=1 := residue31 bad.1
      omega
    · exact good
  · right
    have m := step (i:=B) (by omega)
    have start : z (B+1)=1 := by
      by_contra h
      rcases m.2.2.2 (by omega) with x|x
      · have : z B=1 := residue31 x.1
        omega
      · exact first (residue223 x.1)
    intro i hi
    have cap := down (i:=B+1) (j:=B+1+i) (by omega) (by omega)
    have m := step (i:=B+1+i) (by omega)
    rcases m.2.2.2 (by omega) with good|bad
    · exact good
    · have h : z (B+1+i)=3 := residue223 bad.1
      omega


def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) → (∀ i < L, f i % 480 = 31 ∧ f (i+1)%480 = 31 ∧ (1+f i).factorization 2%4 = 1) → False

def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) → (∀ i < L, f i % 480 = 223 ∧ f (i+1)%480 = 223 ∧ (1+f i).factorization 2%4 = 3) → False

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3.H2 := by
  intro h1 h3 c hc powerful
  obtain ⟨A,hA⟩ := h1 c hc powerful
  obtain ⟨B,hB⟩ := h3 c hc powerful
  refine ⟨B+A+3,?_⟩
  intro a S b u ha hS4 hsub hp hbal f member edges
  rcases extract_runs (A:=A) (B:=B) f (fun i hi => (hp _ (member i hi)).1) edges with three|one
  · exact hB a S ha hS4 hsub hp hbal f (fun i hi => member i (by omega))
      (fun i hi => edges i (by omega)) three
  · let g (i : ℕ) := f (B+1+i)
    apply hA a S ha hS4 hsub hp hbal g
    · intro i hi
      exact member (B+1+i) (by omega)
    · intro i hi
      exact edges (B+1+i) (by omega)
    · exact one

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1
