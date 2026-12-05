import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R2

/-! Refine the binary-seed forest ratio gap using the forced pair 7,13.
Uses the forest identities and coherence in @ANaka's parent reduction. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R2_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R2 (aforest_identity eforest_identity mem_iff_of_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem product_factor {S U : Finset ℕ} (hsub : U ⊆ S) {C D : ℕ}
    (h : C * (∏ p ∈ U,p) ≤ D * (∏ p ∈ U,(p+1))) :
    C * (∏ p ∈ S,p) ≤ D * (∏ p ∈ S,(p+1)) := by
  classical
  rw [← Finset.prod_sdiff hsub, ← Finset.prod_sdiff hsub]
  have hh := Finset.prod_le_prod' (s:=S \ U) (f:=fun p : ℕ => p) (g:=fun p => p+1) (fun p _ => by omega)
  calc
    C * ((∏ p ∈ S \ U,p)*(∏ p ∈ U,p)) = (∏ p ∈ S \ U,p)*(C*(∏ p ∈ U,p)) := by ring
    _ ≤ (∏ p ∈ S \ U,(p+1))*(D*(∏ p ∈ U,(p+1))) := Nat.mul_le_mul hh h
    _ = D*((∏ p ∈ S \ U,(p+1))*(∏ p ∈ U,(p+1))) := by ring

theorem four_primes {S : Finset ℕ} (h3 : 3∈S) (h7 : 7∈S) (h11 : 11∈S) (h13 : 13∈S) :
    256*(∏ p ∈ S,p) ≤ 143*(∏ p ∈ S,(p+1)) := by
  apply product_factor (U := {3,7,11,13})
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  · norm_num [Finset.prod_insert, Finset.prod_singleton]

theorem seven_thirteen {S : Finset ℕ} (h7 : 7∈S) (h13 : 13∈S) :
    16*(∏ p ∈ S,p) ≤ 13*(∏ p ∈ S,(p+1)) := by
  apply product_factor (U := {7,13})
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  · norm_num [Finset.prod_insert,Finset.prod_singleton]

theorem lower_ratio {A Y B X d s C D : ℕ} (split : Y*B=A) (hd : 0<d) (hc : 0<C)
    (bal : (A+1)*s=X*B*d) (pair : C*d≤D*s) : C*Y<D*X := by
  have h : (C*Y)*(B*d)<(D*X)*(B*d) := calc
    (C*Y)*(B*d) = A*(C*d) := by rw [←split]; ring
    _ < (A+1)*(C*d) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ ≤ (A+1)*(D*s) := Nat.mul_le_mul_left _ pair
    _ = D*(X*B*d) := by rw [←bal]; ring
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_right h

theorem upper_ratio {A Y B X Z d s C D : ℕ} (split : Y*B=A) (hd : 0<d) (hc : 0<C)
    (hx : 0<X) (hb : 0<B) (bal : X*B*(1+Z)*s=2*A*Z*d) (pair : C*d≤D*s) : C*X<2*D*Y := by
  have h : (C*X)*(B*(Z*d)) < (2*D*Y)*(B*(Z*d)) := calc
    (C*X)*(B*(Z*d)) = Z*((X*B)*(C*d)) := by ring
    _ < (1+Z)*((X*B)*(C*d)) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = (X*B*(1+Z))*(C*d) := by ring
    _ ≤ (X*B*(1+Z))*(D*s) := Nat.mul_le_mul_left _ pair
    _ = D*(2*A*Z*d) := by rw [←bal]; ring
    _ = (2*D*Y)*(B*(Z*d)) := by rw [←split]; ring
  exact Nat.lt_of_mul_lt_mul_right h

theorem refined_gap {a e K x : ℕ} {P S : Finset ℕ}
    (hsub : S ⊆ P) (hprime : ∀ p∈P, p.Prime)
    (h3 : 3∈S) (h11 : 11∈S) (h7 : 7∈P) (h13 : 13∈P)
    (hpair : 7∈S ↔ 13∈S) (hk : K≤a)
    (ba : (2^a+1)*(∏ p∈S,(p+1)) = 17^x*2^K*(∏ p∈S,p))
    (be : 17^x*2^K*(1+17^e)*(∏ p∈P \ S,(p+1)) = 2*2^a*17^e*(∏ p∈P \ S,p)) :
    (7∈S ∧ 13∈S ∧ 256*2^(a-K)<143*17^x) ∨
    (7∉S ∧ 13∉S ∧ 8*17^x<13*2^(a-K)) := by
  classical
  have split : 2^(a-K)*2^K=2^a := by rw [←pow_add]; congr 1; omega
  by_cases h : 7∈S
  · have h' := hpair.mp h
    exact Or.inl ⟨h,h',lower_ratio split (Finset.prod_pos (fun p hp => (hprime p (hsub hp)).pos)) (by decide) ba (four_primes h3 h h11 h')⟩
  · have h' : 13∉S := fun h' => h (hpair.mpr h')
    have hp : 0 < ∏ p∈P \ S,p := Finset.prod_pos (fun p hp => (hprime p (Finset.mem_sdiff.mp hp).1).pos)
    have hh := upper_ratio split hp (by decide : 0<16) (by positivity : 0<17^x) (by positivity : 0<2^K) be (seven_thirteen (Finset.mem_sdiff.mpr ⟨h7,h⟩) (Finset.mem_sdiff.mpr ⟨h13,h'⟩))
    exact Or.inr ⟨h,h',by omega⟩

theorem lower_x {x d : ℕ} (hlo : 256*2^d<143*17^x) (hhi : 17^x<2^(d+1)) : 10≤x := by
  by_contra! h
  have hx : 17^x ≤ 17^9 := Nat.pow_le_pow_right (by decide) (by omega)
  have hd : d < 37 := by
    by_contra! hdd
    have hh : 2^37 ≤ 2^d := Nat.pow_le_pow_right (by decide) hdd
    norm_num at hx hh
    omega
  interval_cases x <;> interval_cases d <;> norm_num at *


/-- Both forced pairs lie in the binary-seed forest: stronger ratio and x>=10. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 11 ∣ n → 13 ∣ n → ¬ 5 ∣ n →
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({17} : Finset ℕ))
    let a := padicValNat 2 n
    ∀ D : Finset ℕ, (∀ c, c ∈ D ↔ c ∈ P ∧ ∃ q ∈ P, q ∣ 2^a+1 ∧ Relation.ReflTransGen (fun c p : ℕ => p ∈ P ∧ c ∣ p+1) c q) →
    3 ∈ D → 11 ∈ D →
    let K := ∑ p ∈ D, padicValNat 2 (p+1)
    let x := padicValNat 17 (2^a+1) + ∑ p ∈ D, padicValNat 17 (p+1)
    K ≤ a → 16*2^(a-K) < 11*17^x → 17^x < 2^(a-K+1) →  7 ∈ D → 13 ∈ D → 256*2^(a-K) < 143*17^x → 10 ≤ x → a ≤ A

/-- The pair 7,13 lies in the complementary forest: upper ratio <13/8. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 11 ∣ n → 13 ∣ n → ¬ 5 ∣ n →
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({17} : Finset ℕ))
    let a := padicValNat 2 n
    ∀ D : Finset ℕ, (∀ c, c ∈ D ↔ c ∈ P ∧ ∃ q ∈ P, q ∣ 2^a+1 ∧ Relation.ReflTransGen (fun c p : ℕ => p ∈ P ∧ c ∣ p+1) c q) →
    3 ∈ D → 11 ∈ D →
    let K := ∑ p ∈ D, padicValNat 2 (p+1)
    let x := padicValNat 17 (2^a+1) + ∑ p ∈ D, padicValNat 17 (p+1)
    K ≤ a → 16*2^(a-K) < 11*17^x → 17^x < 2^(a-K+1) →  7 ∉ D → 13 ∉ D → 8*17^x < 13*2^(a-K) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R2.H1 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n up single he ha cop h7 h11 h13 h5 P a D rule hd3 hd11 K x hk hlo hhi
  obtain ⟨h17,hs⟩ := simple_of_unique_repeated up.2.ne' single
  obtain ⟨hp,bal⟩ := kernel_balance_one up (Nat.mem_primeFactors.mpr ⟨by decide,h17,up.2.ne'⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at bal
  change (2^a+1)*(1+17^n.factorization 17)*∏ p∈P,(p+1) = 2^(a+1)*17^n.factorization 17*∏ p∈P,p at bal
  have hprime : ∀ p∈P, p.Prime ∧ p≠2 := hp
  have seven : 7∈P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,h7,up.2.ne'⟩⟩,by decide⟩
  have thirteen : 13∈P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,h13,up.2.ne'⟩⟩,by decide⟩
  have absent : 17∉P := by simp [P]
  let F (b : ℕ) (Q : Finset ℕ) := Q.filter (fun c => ∃ q∈Q, q ∣ 2^b+1 ∧ Relation.ReflTransGen (fun c p : ℕ => p∈Q ∧ c ∣ p+1) c q)
  have frule : ∀ b Q c, c∈F b Q ↔ c∈Q ∧ ∃ q∈Q, q ∣ 2^b+1 ∧ Relation.ReflTransGen (fun c p : ℕ => p∈Q ∧ c ∣ p+1) c q := fun b Q c => Finset.mem_filter
  have hD : F a P = D := Finset.ext (fun c => (frule a P c).trans (rule c).symm)
  have hapos : 1≤a := by change 1≤padicValNat 2 n; omega
  have ba := aforest_identity F frule (by decide : Nat.Prime 17) (by decide) hapos hprime absent bal
  have be := eforest_identity F frule (by decide : Nat.Prime 17) (by decide) hapos hprime absent bal
  have hpair := mem_iff_of_dvd F frule (by decide : Nat.Prime 17) hprime bal (by decide : Nat.Prime 7) (by decide) (by decide) thirteen (by decide : 7 ∣ 13+1)
  rw [hD] at ba be hpair
  rw [pow_succ'] at be
  change (2^a+1)*(∏ p∈D,(p+1))=17^x*2^K*(∏ p∈D,p) at ba
  change 17^x*2^K*(1+17^n.factorization 17)*(∏ p∈P \ D,(p+1))=2*2^a*17^n.factorization 17*(∏ p∈P \ D,p) at be
  have sub : D⊆P := fun c hc => ((rule c).mp hc).1
  rcases refined_gap sub (fun p hp => (hprime p hp).1) hd3 hd11 seven thirteen hpair hk ba be with h|h
  · exact (hA n up single he ha cop h7 h11 h13 h5 D rule hd3 hd11 hk hlo hhi h.1 h.2.1 h.2.2 (lower_x h.2.2 hhi)).trans (le_max_left A B)
  · exact (hB n up single he ha cop h7 h11 h13 h5 D rule hd3 hd11 hk hlo hhi h.1 h.2.1 h.2.2).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R2_H1_R1
