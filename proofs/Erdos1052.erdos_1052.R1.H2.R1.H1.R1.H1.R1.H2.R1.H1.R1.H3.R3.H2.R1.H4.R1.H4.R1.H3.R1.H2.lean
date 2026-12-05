import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1

/-! Moments and ternary parity of the actual seed prime divisors in the three residual balances following 47. -/
namespace OMA.Q47TerminalParity
open Finset

def seed (p : ℕ) := (2^(8*p)+1)/257

/-- Data shared by the three residual equations after removing 127. -/
structure Source (p z D v : ℕ) (S : Finset ℕ) : Prop where
  prime : p.Prime
  large : 53 ≤ p
  row : D ∈ ({8608629087,2152976517,8631514233}:Finset ℕ)
  order : ∀r : ℕ, r.Prime → r ∣ seed p → r=257 ∨ 32*p ∣ r-1
  ordinary : ∀r∈S, 127<r ∧ r.Prime
  balance : seed p*2^z*(∏r∈S,(r+1)) = 2^(8*p+1)*D*(∏r∈S,r)
  budget : ∑r∈S,(r+1).factorization 3 = v

theorem seed_mod_three {p : ℕ} (odd : Odd p) : seed p % 3 = 1 := by
  obtain ⟨u, rfl⟩ := odd
  have index : 8*(2*u+1)=16*u+8 := by omega
  have a : 2^16 ≡ 1 [MOD 771] := by decide
  have b := (a.pow u).mul (Nat.ModEq.refl (2^8))
  rw [one_pow,one_mul,←pow_mul,←pow_add] at b
  change _ % 771 = _ at b
  norm_num only [Nat.reducePow,Nat.reduceMod] at b
  unfold seed
  rw [index]
  omega

private theorem scalar_small {r D : ℕ} (row : D∈({8608629087,2152976517,8631514233}:Finset ℕ))
    (rp : r.Prime) (dv : r∣D) : r≤127 := by
  have h : ∀d∈({8608629087,2152976517,8631514233}:Finset ℕ),∀x∈d.primeFactors,x≤127 := by
    decide +kernel
  have pos : ∀d∈({8608629087,2152976517,8631514233}:Finset ℕ),d≠0 := by decide
  exact h D row r ((Nat.mem_primeFactors_of_ne_zero (pos D row)).mpr ⟨rp,dv⟩)

theorem seed_dvd_support {p z D v S} (src : Source p z D v S) : seed p ∣ ∏r∈S,r := by
  have dv : seed p ∣ 2^(8*p+1)*D*(∏r∈S,r) := by
    rw [←src.balance]
    exact (dvd_mul_right (seed p) _).mul_right _
  refine Nat.Coprime.dvd_of_dvd_mul_left ?_ dv
  apply Nat.coprime_of_dvd
  intro t tp td ds
  have small : t ≤ 127 := by
    rcases tp.dvd_mul.mp ds with a|b
    · exact (Nat.le_of_dvd (by decide) (tp.dvd_of_dvd_pow a)).trans (by decide)
    · exact scalar_small src.row tp b
  rcases src.order t tp td with eq|step
  · omega
  · have bound := Nat.le_of_dvd (show 0<t-1 by have := tp.two_le; omega) step
    have := src.large
    omega

theorem seed_squarefree {p z D v S} (src : Source p z D v S) : Squarefree (seed p) := by
  have h : Squarefree (∏r∈S,r) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro r rm t tm ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
        (src.ordinary r rm).2 (src.ordinary t tm).2).mpr ne)
    · exact fun r rm => (src.ordinary r rm).2.prime.squarefree
  exact h.squarefree_of_dvd (seed_dvd_support src)

theorem prime_in_support {p z D v S t} (src : Source p z D v S)
    (tp : t.Prime) (dt : t∣seed p) : t∈S := by
  obtain ⟨r,rm,dr⟩ := (Prime.dvd_finsetProd_iff tp.prime _).mp (dt.trans (seed_dvd_support src))
  exact (Nat.prime_dvd_prime_iff_eq tp (src.ordinary r rm).2).mp dr ▸ rm

theorem seed_exact {p : ℕ} (odd : Odd p) : 257 * seed p = 2^(8*p)+1 := by
  unfold seed
  apply Nat.mul_div_cancel'
  obtain ⟨u,rfl⟩ := odd
  have a : 2^16 ≡ 1 [MOD 257] := by decide
  have b := (a.pow u).mul (Nat.ModEq.refl (2^8))
  rw [one_pow,one_mul,←pow_mul,←pow_add] at b
  change _ % 257 = _ at b
  norm_num only [Nat.reducePow,Nat.reduceMod] at b
  rw [show 8*(2*u+1)=16*u+8 by omega]
  omega


theorem seed_mod_1024 {p : ℕ} (lo : 53≤p) (odd : Odd p) : seed p % 1024=769 := by
  have power : 1024∣2^(8*p) := pow_dvd_pow 2 (by omega : 10≤8*p)
  have one : 257*seed p ≡ 1 [MOD 1024] := by
    rw [seed_exact odd]
    change (2^(8*p)+1)%1024=1
    omega
  have inv : 769*257 ≡ 1 [MOD 1024] := by decide
  have ret : seed p ≡ 769 [MOD 1024] := calc
    seed p ≡ (769*257)*seed p [MOD 1024] := by
      simpa only [one_mul] using inv.symm.mul (Nat.ModEq.refl (seed p))
    _ ≡ 769 [MOD 1024] := by
      rw [Nat.mul_assoc]
      simpa only [mul_one] using (Nat.ModEq.refl 769).mul one
  exact ret

/-- Summing the normalized prime offsets retains the complete first-order
information modulo 1024 since all cross terms are already multiples of 1024. -/
private theorem product_expansion (p : ℕ) {F : Finset ℕ}
    (valid : ∀r∈F,0<r ∧ 32*p∣r-1) :
    (∏r∈F,r) ≡ 1+(32*p)*(∑r∈F,(r-1)/(32*p)) [MOD 1024] := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert t F off ih =>
    have td := valid t (Finset.mem_insert_self _ _)
    have tail := ih (fun r rm => valid r (Finset.mem_insert_of_mem rm))
    have tf : t=1+(32*p)*((t-1)/(32*p)) := by rw [Nat.mul_div_cancel' td.2]; omega
    rw [Finset.prod_insert off,Finset.sum_insert off]
    let k := (t-1)/(32*p)
    let s := ∑r∈F,(r-1)/(32*p)
    change t*(∏r∈F,r) ≡ 1+(32*p)*(k+s) [MOD 1024]
    calc
      t*(∏r∈F,r) ≡ (1+(32*p)*k)*(1+(32*p)*s) [MOD 1024] :=
        (show t ≡ 1+(32*p)*k [MOD 1024] from congrArg (fun w : ℕ => w%1024) tf).mul tail
      _ ≡ 1+(32*p)*(k+s) [MOD 1024] := by
        have eq : (1+(32*p)*k)*(1+(32*p)*s) =
            (1+(32*p)*(k+s))+1024*(p^2*k*s) := by ring
        simp only [Nat.ModEq,eq,Nat.add_mul_mod_self_left]

private theorem prime_steps {p z D v S} (src : Source p z D v S) (off : 257∉S)
    {r : ℕ} (rm : r∈(seed p).primeFactors) : 0<r ∧ 32*p∣r-1 := by
  have sq := seed_squarefree src
  obtain ⟨rp,rd⟩ := (Nat.mem_primeFactors_of_ne_zero sq.ne_zero).mp rm
  have rs := prime_in_support src rp rd
  exact ⟨rp.pos,(src.order r rp rd).resolve_left (fun h => off (h ▸ rs))⟩

theorem offset_moment {p z D v S} (src : Source p z D v S) (off : 257∉S) :
    (p*(∑r∈(seed p).primeFactors,(r-1)/(32*p)))%32=24 := by
  have ex := product_expansion p (fun r rm => prime_steps src off rm)
  rw [Nat.prod_primeFactors_of_squarefree (seed_squarefree src)] at ex
  have odd := src.prime.odd_of_ne_two (by have := src.large; omega)
  have val := seed_mod_1024 src.large odd
  rw [Nat.mul_assoc] at ex
  change seed p % 1024=(1+32*(p*_))%1024 at ex
  omega

theorem low_dyadic_prime {p z D v S} (src : Source p z D v S) (off : 257∉S) :
    ∃r∈S, r∣seed p ∧ 32*p∣r-1 ∧ 5≤(r-1).factorization 2 ∧ (r-1).factorization 2≤8 := by
  have sq := seed_squarefree src
  have odd := src.prime.odd_of_ne_two (by have := src.large; omega)
  have val := seed_mod_1024 src.large odd
  have existsLow : ∃r∈(seed p).primeFactors,¬512∣r-1 := by
    by_contra! high
    have all : ∀ r∈(seed p).primeFactors, r ≡ 1 [MOD 512] := by
      intro r rm
      have dv := high r rm
      have pos := (prime_steps src off rm).1
      change r%512=1
      omega
    have prod := Nat.ModEq.prod_one all
    rw [Nat.prod_primeFactors_of_squarefree sq] at prod
    change seed p%512=1 at prod
    omega
  obtain ⟨r,rm,stop⟩ := existsLow
  obtain ⟨rp,rd⟩ := (Nat.mem_primeFactors_of_ne_zero sq.ne_zero).mp rm
  have step := (prime_steps src off rm).2
  have nz : r-1≠0 := by have := rp.two_le; omega
  have first : 2^5∣r-1 := (dvd_mul_right 32 p).trans step
  refine ⟨r,prime_in_support src rp rd,rd,step,(Nat.prime_two.pow_dvd_iff_le_factorization nz).mp first,?_⟩
  by_contra! more
  exact stop ((Nat.prime_two.pow_dvd_iff_le_factorization nz).mpr (by omega : 9≤(r-1).factorization 2))

/-- Every odd exponent gives the cyclotomic quotient its own residue mod 257. -/
theorem seed_mod_257 {p : ℕ} (odd : Odd p) : seed p %257=p%257 := by
  obtain ⟨u,rfl⟩ := odd
  induction u with
  | zero => decide
  | succ u ih =>
    have old := seed_exact (show Odd (2*u+1) from ⟨u,rfl⟩)
    have suc := seed_exact (show Odd (2*(u+1)+1) from ⟨u+1,rfl⟩)
    have idx : 8*(2*(u+1)+1)=16+8*(2*u+1) := by omega
    rw [idx,pow_add] at suc
    norm_num only [Nat.reducePow] at suc
    have recurrence : seed (2*(u+1)+1)+255=65536*seed (2*u+1) := by omega
    omega

theorem not_index_257 {p z D v S} (src : Source p z D v S) (off : 257∉S) : p≠257 := by
  rintro rfl
  have mod := seed_mod_257 (show Odd 257 from ⟨128,rfl⟩)
  have pr : Nat.Prime 257 := by norm_num1
  have dv : 257 ∣ seed 257 := Nat.dvd_of_mod_eq_zero (mod.trans (by decide))
  exact off (prime_in_support src pr dv)

private theorem residue_product {F : Finset ℕ} (ok : ∀r∈F,¬3∣r) :
    (∏r∈F,r) ≡ 2^(F.filter (fun r => r%3=2)).card [MOD 3] := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert t F off ih =>
    have nz := ok t (Finset.mem_insert_self _ _)
    have tail := ih (fun r rm => ok r (Finset.mem_insert_of_mem rm))
    rw [Finset.prod_insert off]
    by_cases ht : t%3=2
    · have tr : t ≡ 2 [MOD 3] := ht
      have absent : t∉F.filter (fun r => r%3=2) := fun h => off (Finset.mem_filter.mp h).1
      simpa [Finset.filter_insert,ht,absent,pow_succ,Nat.mul_comm] using tr.mul tail
    · have tr : t ≡ 1 [MOD 3] := by change t%3=1; omega
      simpa [Finset.filter_insert,ht] using tr.mul tail

theorem even_ternary_seeds {p z D v S} (src : Source p z D v S) :
    Even (((seed p).primeFactors.filter (fun r => r%3=2)).card) ∧
    ((seed p).primeFactors.filter (fun r => r%3=2)).card ≤ v := by
  let A := (seed p).primeFactors.filter (fun r => r%3=2)
  have sq := seed_squarefree src
  have mem {r} (hr : r∈(seed p).primeFactors) : r∈S := by
    obtain ⟨rp,rd⟩ := (Nat.mem_primeFactors_of_ne_zero sq.ne_zero).mp hr
    exact prime_in_support src rp rd
  have prod := residue_product (F:=(seed p).primeFactors) (by
    intro r rm dv
    have rp := ((Nat.mem_primeFactors_of_ne_zero sq.ne_zero).mp rm).1
    have er := (Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp dv
    have := (src.ordinary r (mem rm)).1
    omega)
  rw [Nat.prod_primeFactors_of_squarefree sq] at prod
  change seed p %3=2^A.card%3 at prod
  have residue := seed_mod_three (src.prime.odd_of_ne_two (by have := src.large; omega))
  constructor
  · rcases Nat.even_or_odd A.card with he|⟨j,odd⟩
    · exact he
    · have bad := ((show 2^2 ≡ 1 [MOD 3] by decide).pow j).mul (Nat.ModEq.refl 2)
      rw [one_pow,one_mul,←pow_mul,←Nat.pow_succ] at bad
      change 2^(2*j+1)%3=2 at bad
      rw [←odd] at bad
      omega
  · have subset : A⊆S := fun _ h => mem (Finset.mem_filter.mp h).1
    have positive : ∀r∈A,1≤(r+1).factorization 3 := by
      intro r rm
      have val := (Finset.mem_filter.mp rm).2
      exact Nat.prime_three.factorization_pos_of_dvd (by omega : r+1≠0) (by omega)
    calc
      A.card = ∑r∈A,(1:ℕ) := by simp
      _ ≤ ∑r∈A,(r+1).factorization 3 := Finset.sum_le_sum positive
      _ ≤ ∑r∈S,(r+1).factorization 3 := Finset.sum_le_sum_of_subset_of_nonneg subset (by intros; omega)
      _ = v := src.budget

end OMA.Q47TerminalParity

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro p S
  dsimp only
  rintro ⟨prime,floor,order,ordinary,bal,_,cost,_⟩
  have src : OMA.Q47TerminalParity.Source p 40 2152976517 4 S :=
    ⟨prime,floor,by decide,order,fun q qm=>⟨(ordinary q qm).1,(ordinary q qm).2.1⟩,bal,cost⟩
  have off : 257∉S := fun h => (ordinary 257 h).2.2 (by decide)
  have odd := prime.odd_of_ne_two (by omega)
  have pair := OMA.Q47TerminalParity.even_ternary_seeds src
  exact ⟨OMA.Q47TerminalParity.seed_squarefree src,OMA.Q47TerminalParity.seed_mod_1024 floor odd,
    OMA.Q47TerminalParity.seed_mod_257 odd,OMA.Q47TerminalParity.not_index_257 src off,
    OMA.Q47TerminalParity.offset_moment src off,pair.1,pair.2,
    OMA.Q47TerminalParity.low_dyadic_prime src off⟩
