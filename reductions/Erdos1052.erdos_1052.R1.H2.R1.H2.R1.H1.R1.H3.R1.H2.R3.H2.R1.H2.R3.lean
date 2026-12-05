import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R3.H2.R1.H2.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R3.H2.R1.H2
-- Credit: @wardethan2000-eng

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R3

/-- Bound the rises on the initial segment consisting of simple primes at least 2100. -/
def H1 : Prop :=
  let w := fun (U : Finset ℕ) => ∏ z ∈ U, ((z:ℚ)+1)/((z:ℚ)-2-(U.card:ℚ))
  let good := fun (U : Finset ℕ) => ∀ z ∈ U, 128 ≤ z ∧ U.card+3 ≤ z
  let witness := fun (t : Fin 1100221) (p n : ℕ) (S : Finset ℕ) =>
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n/2^a) ∧
    (∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n) ∧ good S ∧ w S ≤ 2101/2097 ∧
    4∣a ∧ 3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
      w N ≤ 2101/2097 → (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧
      ∀ z ∈ N, z%3=2 → Even (n.factorization z)) ∧
    16∣a ∧ a%64≠32 ∧ 31∣n ∧
    (∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) ∧
    607∣n ∧ 223∣n ∧ ¬433∣n ∧ ¬991∣n ∧ ¬1213∣n ∧ ¬1783∣n ∧ ¬3967∣n ∧
    (t:ℕ)∈S ∧ S.card≤44 ∧ p∈n.primeFactors ∧ p≠2 ∧ p∉S ∧ (∃ q∈S, p∣1+q^n.factorization q)
  let L := fun (p : ℕ) => (p+1).primeFactors.sup id
  let d := fun (p : ℕ) => (p+1)/L p
  let edge := fun (n : ℕ) (S : Finset ℕ) (x y : ℕ) =>
    2100 ≤ x ∧ x ∈ n.primeFactors ∧ x ∉ S ∧ L x=y
  ∀ t : Fin 1100221, ∃ B : ℕ, ∀ (n p : ℕ) (S : Finset ℕ),
    witness t p n S → (p%4=3 ∨ 2100≤L p) → ∀ r : ℕ,
    Relation.ReflTransGen (edge n S) p r → (r<2100 ∨ r∈S) →
    ∀ g : ℕ → ℕ,
    (∀ x y, edge n S x y → g x = g y + (if d y < d x then 1 else 0)) → g p ≤ g r+B

/-- Bound the remaining rise count starting at the first repeated prime reached by that segment. -/
def H2 : Prop :=
  let w := fun (U : Finset ℕ) => ∏ z ∈ U, ((z:ℚ)+1)/((z:ℚ)-2-(U.card:ℚ))
  let good := fun (U : Finset ℕ) => ∀ z ∈ U, 128 ≤ z ∧ U.card+3 ≤ z
  let witness := fun (t : Fin 1100221) (p n : ℕ) (S : Finset ℕ) =>
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n/2^a) ∧
    (∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n) ∧ good S ∧ w S ≤ 2101/2097 ∧
    4∣a ∧ 3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
      w N ≤ 2101/2097 → (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧
      ∀ z ∈ N, z%3=2 → Even (n.factorization z)) ∧
    16∣a ∧ a%64≠32 ∧ 31∣n ∧
    (∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) ∧
    607∣n ∧ 223∣n ∧ ¬433∣n ∧ ¬991∣n ∧ ¬1213∣n ∧ ¬1783∣n ∧ ¬3967∣n ∧
    (t:ℕ)∈S ∧ S.card≤44 ∧ p∈n.primeFactors ∧ p≠2 ∧ p∉S ∧ (∃ q∈S, p∣1+q^n.factorization q)
  let L := fun (p : ℕ) => (p+1).primeFactors.sup id
  let d := fun (p : ℕ) => (p+1)/L p
  let edge := fun (n : ℕ) (S : Finset ℕ) (x y : ℕ) =>
    2100 ≤ x ∧ x ∈ n.primeFactors ∧ x ∉ S ∧ L x=y
  ∀ t : Fin 1100221, ∃ B : ℕ, ∀ (n p : ℕ) (S : Finset ℕ),
    witness t p n S → (p%4=3 ∨ 2100≤L p) → ∀ r : ℕ,
    Relation.ReflTransGen (edge n S) p r → 2100≤r → r∈S →
    ∀ f : ℕ → ℕ, f 2=0 → (∀ x, x.Prime → x≠2 →
      f x = f (L x) + (if d (L x) < d x then 1 else 0)) → f r ≤ B

-- Parent primality and strict descent follow the proof in the parent reduction by Pixelstorm44.
lemma parent_spec {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    (((p+1).primeFactors.sup id)).Prime ∧ ((p+1).primeFactors.sup id) ∣ p+1 ∧ ((p+1).primeFactors.sup id) < p := by
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  have d : 2 ∣ p+1 := by omega
  have mem : 2 ∈ (p+1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d,by omega⟩
  obtain ⟨r,hr,eq⟩ := Finset.exists_mem_eq_sup (p+1).primeFactors ⟨2,mem⟩ id
  have hm : ((p+1).primeFactors.sup id) ∈ (p+1).primeFactors := by simpa [eq] using hr
  obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hm
  refine ⟨rp,rd,?_⟩
  have ne : ((p+1).primeFactors.sup id) ≠ p+1 := by
    rintro e
    rw [e] at rp
    have := hp.two_le
    have := (Nat.dvd_prime rp).mp d
    omega
  have le := Nat.le_of_dvd (Nat.succ_pos _) rd
  have diff : ((p+1).primeFactors.sup id) ≠ p := by
    intro e
    rw [e] at rd
    exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp rd))
  omega

/-- The prime decreases and the recurrence can add at most one at a step. -/
lemma count_le_prime (f : ℕ → ℕ) (root : f 2=0)
    (step : ∀ x : ℕ, x.Prime → x≠2 →
      f x = f (((x+1).primeFactors.sup id)) + (if ((((x+1).primeFactors.sup id)+1)/((((x+1).primeFactors.sup id)+1).primeFactors.sup id)) < ((x+1)/((x+1).primeFactors.sup id)) then 1 else 0))
    {p : ℕ} (hp : p.Prime) : f p ≤ p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h2 : p=2
    · simp [h2,root]
    obtain ⟨hr,_,hlt⟩ := parent_spec hp h2
    have prev := ih _ hlt hr
    rw [step p hp h2]
    split <;> omega


lemma next_mem {n x : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n)
    (hx : x ∈ n.primeFactors) (hs : x ∉ S) (large : 2100≤x) :
    (x+1).primeFactors.sup id ≠ 2 → (x+1).primeFactors.sup id ∈ n.primeFactors := by
  intro two
  let r := (x+1).primeFactors.sup id
  have xp := Nat.prime_of_mem_primeFactors hx
  have xd := Nat.dvd_of_mem_primeFactors hx
  have h2 : x≠2 := by omega
  have xone : n.factorization x=1 := by
    have pos := xp.factorization_pos_of_dvd hn.2.ne' xd
    have lt : ¬2≤n.factorization x := fun h =>
      hs ((spec x).mpr ⟨xp,h2,(xp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    omega
  have comp : 1+x^n.factorization x ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hx
  rw [xone,pow_one,Nat.add_comm] at comp
  obtain ⟨rp,rd,_⟩ := parent_spec xp h2
  exact Nat.mem_primeFactors.mpr ⟨rp,(rp.dvd_mul.mp (rd.trans comp)).resolve_left
    (fun h => two ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h)),hn.2.ne'⟩

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1.H2 := by
  intro frontBound tailBound t
  obtain ⟨A,hA⟩ := frontBound t
  obtain ⟨B,hB⟩ := tailBound t
  refine ⟨max B 2100+A,?_⟩
  rintro p ⟨⟨n,S,data⟩,branch⟩ f root step
  let L := fun x : ℕ => (x+1).primeFactors.sup id
  let d := fun x : ℕ => (x+1)/L x
  let edge := fun x y : ℕ => 2100≤x ∧ x∈n.primeFactors ∧ x∉S ∧ L x=y
  have pm : p∈n.primeFactors := data.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have spec : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n := data.2.2.1
  have exit_path (x : ℕ) (xp : x.Prime) (xm : x∈n.primeFactors ∨ x=2) :
      ∃ r : ℕ, Relation.ReflTransGen edge x r ∧ r.Prime ∧ (r<2100 ∨ r∈S) := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases low : x<2100
      · exact ⟨x,.refl,xp,Or.inl low⟩
      by_cases rep : x∈S
      · exact ⟨x,.refl,xp,Or.inr rep⟩
      have x2 : x≠2 := by omega
      have mem := xm.resolve_right x2
      obtain ⟨pr,_,lt⟩ := parent_spec xp x2
      have nxt : L x ∈ n.primeFactors ∨ L x=2 := by
        by_cases h2 : L x=2
        · exact Or.inr h2
        · exact Or.inl (next_mem data.1 spec mem rep (Nat.le_of_not_gt low) h2)
      obtain ⟨r,path,rp,stop⟩ := ih (L x) lt pr nxt
      exact ⟨r,path.head (show edge x (L x) from ⟨Nat.le_of_not_gt low,mem,rep,rfl⟩),rp,stop⟩
  obtain ⟨r,path,rp,stop⟩ := exit_path p (Nat.prime_of_mem_primeFactors pm) (Or.inl pm)
  have localStep : ∀ x y, edge x y → f x = f y+(if d y<d x then 1 else 0) := by
    rintro x _ ⟨xl,xm,_,rfl⟩
    exact step x (Nat.prime_of_mem_primeFactors xm) (by omega)
  have pre := hA n p S data branch r path stop f localStep
  have rest : f r ≤ max B 2100 := by
    by_cases lo : r<2100
    · exact (count_le_prime f root step rp).trans (lo.le.trans (le_max_right ..))
    · exact (hB n p S data branch r path (Nat.le_of_not_gt lo) (stop.resolve_left lo) f root step).trans (le_max_left ..)
  exact pre.trans (Nat.add_le_add_right rest A)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R3
