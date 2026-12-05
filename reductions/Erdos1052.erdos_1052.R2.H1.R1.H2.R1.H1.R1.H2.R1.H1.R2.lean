import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H2_R1

/-! Count the primes supplying q by grouping equal odd cofactors after removing q.
For positive exponent pairs (b,h) with at most one copy per label,
2 D^3 ≤ 9 M (sum b)(sum h), where D counts the points and M counts the labels. The proof sums a nonnegative linear function on the lattice. The constant
is sharp in the lattice problem, as witnessed by b+h ≤ N with one label.

One remaining task bounds the number of distinct cofactors. The other handles
one cofactor at a time, and only when the product of the mean exponents exceeds q.
In all other single-cofactor families the multiplicity is at most 9*q/2. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H2_R1_H1_R2
open Finset


private theorem linear_strip (K V : ℕ) (N : ℕ) :
    2*V*(∑ i ∈ range N, (K-V*(i+1))) + (K-V*N)^2 ≤ K^2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.mul_add]
    let a := K-V*n
    have nx : K-V*(n+1) = a-V := by dsimp [a]; rw [Nat.mul_succ]; omega
    change 2*V*(∑ i ∈ range n, (K-V*(i+1))) + 2*V*(K-V*(n+1)) + (K-V*(n+1))^2 ≤ _
    rw [nx]
    have step : 2*V*(a-V)+(a-V)^2 ≤ a^2 := by
      by_cases h : V ≤ a
      · calc
          _ ≤ 2*V*(a-V)+(a-V)^2+V^2 := Nat.le_add_right _ _
          _ = (a-V+V)^2 := by ring
          _ = _ := by rw [Nat.sub_add_cancel h]
      · simp [Nat.sub_eq_zero_of_le (by omega : a≤V)]
    change 2*V*(∑ i ∈ range n, (K-V*(i+1)))+a^2≤K^2 at ih
    omega

private theorem quadratic_strip (K V : ℕ) (N : ℕ) :
    3*V*(∑ i ∈ range N, (K-V*(i+1))^2) + (K-V*N)^3 ≤ K^3 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.mul_add]
    let a := K-V*n
    have nx : K-V*(n+1) = a-V := by dsimp [a]; rw [Nat.mul_succ]; omega
    change 3*V*(∑ i ∈ range n, (K-V*(i+1))^2) + 3*V*(K-V*(n+1))^2 + (K-V*(n+1))^3 ≤ _
    rw [nx]
    have step : 3*V*(a-V)^2+(a-V)^3 ≤ a^3 := by
      by_cases h : V ≤ a
      · calc
          _ ≤ 3*V*(a-V)^2+(a-V)^3+(3*V^2*(a-V)+V^3) := Nat.le_add_right _ _
          _ = (a-V+V)^3 := by ring
          _ = _ := by rw [Nat.sub_add_cancel h]
      · simp [Nat.sub_eq_zero_of_le (by omega : a≤V)]
    change 3*V*(∑ i ∈ range n, (K-V*(i+1))^2)+a^3≤K^3 at ih
    omega

private theorem triangle_sum (K P Q X Y : ℕ) :
    6*P*Q*(∑ i ∈ range X, ∑ j ∈ range Y, (K-P*(i+1)-Q*(j+1))) ≤ K^3 := by
  have row (i : ℕ) : 2*Q*(∑ j ∈ range Y, (K-P*(i+1)-Q*(j+1))) ≤ (K-P*(i+1))^2 := by
    have := linear_strip (K-P*(i+1)) Q Y; omega
  have total := Finset.sum_le_sum (s:=range X) (fun i _ => row i)
  rw [←Finset.mul_sum] at total
  have outer := quadratic_strip K P X
  calc
    _ = (3*P)*(2*Q*(∑ i ∈ range X, ∑ j ∈ range Y, (K-P*(i+1)-Q*(j+1)))) := by ring
    _ ≤ (3*P)*(∑ i ∈ range X, (K-P*(i+1))^2) := Nat.mul_le_mul_left _ total
    _ ≤ K^3 := by omega

/-- Coordinates are recorded starting at zero. Their positive values are x+1 and y+1.
The estimate allows one copy of each point per distinct label. -/
theorem cubic {ι τ : Type*} [DecidableEq ι] [DecidableEq τ] (S : Finset ι)
    (x y : ι → ℕ) (label : ι → τ)
    (inj : Set.InjOn (fun i => (label i,x i,y i)) (↑S : Set ι)) :
    2*S.card^3 ≤ 9*(S.image label).card*(∑ i ∈ S, (x i+1))*(∑ i ∈ S,(y i+1)) := by
  classical
  let D := S.card
  let A := ∑ i ∈ S, (x i+1)
  let E := ∑ i ∈ S, (y i+1)
  let M := (S.image label).card
  change 2*D^3 ≤ 9*M*A*E
  by_cases empty : S=∅
  · simp [D,A,E,empty]
  have ne := Finset.nonempty_iff_ne_empty.mpr empty
  have ad (i : ι) (hi : i∈S) : x i+1 ≤ A := Finset.single_le_sum (f:=fun j => x j+1) (fun _ _ => Nat.zero_le _) hi
  have ed (i : ι) (hi : i∈S) : y i+1 ≤ E := Finset.single_le_sum (f:=fun j => y j+1) (fun _ _ => Nat.zero_le _) hi
  obtain ⟨i,hi⟩:=ne
  have ap : 0<A := lt_of_lt_of_le (Nat.succ_pos _) (ad i hi)
  have ep : 0<E := lt_of_lt_of_le (Nat.succ_pos _) (ed i hi)
  let K := 3*A*E
  let P := D*E
  let Q := D*A
  let w (b h : ℕ) := K-P*(b+1)-Q*(h+1)
  let W := ∑ i ∈ S, w (x i) (y i)
  have each (i : ι) : K ≤ w (x i) (y i)+P*(x i+1)+Q*(y i+1) := by dsimp [w]; omega
  have low := Finset.sum_le_sum (s:=S) (fun i _ => each i)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum] at low
  change D*K ≤ W+P*A+Q*E at low
  have lower : D*A*E ≤ W := by dsimp [K,P,Q] at low; nlinarith only [low]
  let f (i : ι) := (label i,x i,y i)
  let ww (t : τ × ℕ × ℕ) := w t.2.1 t.2.2
  have subset : S.image f ⊆ (S.image label) ×ˢ ((range A) ×ˢ (range E)) := by
    intro t ht
    obtain ⟨i,hi,rfl⟩:=mem_image.mp ht
    exact mem_product.mpr ⟨mem_image_of_mem label hi,mem_product.mpr
      ⟨mem_range.mpr (ad i hi),mem_range.mpr (ed i hi)⟩⟩
  have upper : W ≤ M*(∑ b ∈ range A, ∑ h ∈ range E, w b h) := by
    calc
      W = ∑ t ∈ S.image f, ww t := by rw [sum_image inj]
      _ ≤ ∑ t ∈ (S.image label) ×ˢ ((range A) ×ˢ (range E)), ww t := sum_le_sum_of_subset subset
      _ = _ := by simp [ww,M,sum_product]
  have tr := triangle_sum K P Q A E
  change 6*P*Q*(∑ b ∈ range A, ∑ h ∈ range E, w b h) ≤ K^3 at tr
  have all : 6*P*Q*(D*A*E) ≤ M*K^3 := calc
    _ ≤ 6*P*Q*(M*(∑ b ∈ range A, ∑ h ∈ range E, w b h)) := Nat.mul_le_mul_left _ (lower.trans upper)
    _ = M*(6*P*Q*(∑ b ∈ range A, ∑ h ∈ range E, w b h)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ tr
  have cancel : (3*A^2*E^2)*(2*D^3) ≤ (3*A^2*E^2)*(9*M*A*E) := by
    dsimp [K,P,Q] at all
    nlinarith only [all]
  exact Nat.le_of_mul_le_mul_left cancel (by positivity)


/-- Every source in S has exponent one in n and supplies some q from its successor p+1.
The label deletes all powers of both 2 and q from p+1. -/
theorem donor_coordinates {n q : ℕ} (hq : q.Prime) (q2 : q ≠ 2)
    (S : Finset ℕ) (hs : ∀ p ∈ S, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 ∧ q ∣ p+1) :
    2*S.card^3 ≤ 9*(S.image (fun p => ordCompl[q] (ordCompl[2] (p+1)))).card *
      (∑ p ∈ S, (p+1).factorization 2) * (∑ p ∈ S, (p+1).factorization q) := by
  classical
  let b (p : ℕ) := (p+1).factorization 2
  let h (p : ℕ) := (p+1).factorization q
  let w (p : ℕ) := ordCompl[q] (ordCompl[2] (p+1))
  have pos (p : ℕ) (pm : p ∈ S) : 0 < b p ∧ 0 < h p := by
    have z := hs p pm
    have po := (Nat.prime_of_mem_primeFactors z.1).odd_of_ne_two z.2.1
    exact ⟨Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) po.add_one.two_dvd,
      hq.factorization_pos_of_dvd (Nat.succ_ne_zero _) z.2.2.2⟩
  have eqn (p : ℕ) : 2^b p * (q^h p * w p) = p+1 := by
    have hv : (ordCompl[2] (p+1)).factorization q = h p := by
      rw [Nat.factorization_ordCompl,Finsupp.erase_ne q2]
    change 2^b p * (q^h p * ordCompl[q] (ordCompl[2] (p+1))) = p+1
    rw [← hv, Nat.ordProj_mul_ordCompl_eq_self]
    exact Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  have inj : Set.InjOn (fun p => (w p,b p-1,h p-1)) (↑S : Set ℕ) := by
    intro p pm r rm eq
    have pw := congrArg Prod.fst eq
    have pb := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) eq
    have ph := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) eq
    change w p = w r at pw
    change b p-1=b r-1 at pb
    change h p-1=h r-1 at ph
    obtain ⟨bp,hp⟩ := pos p pm
    obtain ⟨br,hr⟩ := pos r rm
    have eb : b p=b r := by omega
    have eh : h p=h r := by omega
    have same := eqn p
    rw [eb,eh,pw,eqn r] at same
    omega
  have cubicBound := cubic S (fun p => b p-1) (fun p => h p-1) w inj
  have bs : (∑ p ∈ S, (b p-1+1)) = ∑ p ∈ S, b p :=
    sum_congr rfl (fun p hp => Nat.sub_add_cancel (pos p hp).1)
  have vs : (∑ p ∈ S, (h p-1+1)) = ∑ p ∈ S, h p :=
    sum_congr rfl (fun p hp => Nat.sub_add_cancel (pos p hp).2)
  rw [bs,vs] at cubicBound
  exact cubicBound

theorem donor_count {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime) (q2 : q ≠ 2)
    (S : Finset ℕ) (hs : ∀ p ∈ S, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 ∧ q ∣ p+1) :
    2*S.card^3 ≤ 9*(S.image (fun p => ordCompl[q] (ordCompl[2] (p+1)))).card *
      (n.factorization 2+1) * n.factorization q := by
  let b (p : ℕ) := (p+1).factorization 2
  have cubicBound := donor_coordinates hq q2 S hs
  have sub : S ⊆ n.primeFactors := fun p hp => (hs p hp).1
  have budget (r : ℕ) : (∑ p ∈ S, (p+1).factorization r) ≤ (2*n).factorization r := by
    obtain ⟨np,prod⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
    rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod np.ne'] at prod
    rw [← prod,
      Nat.factorization_prod_apply (g:=fun p => 1+p^n.factorization p) (fun p _ => by positivity)]
    calc
      _ = ∑ p ∈ S, (1+p^n.factorization p).factorization r := by
        apply sum_congr rfl
        intro p pm
        rw [(hs p pm).2.2.1,pow_one,add_comm]
      _ ≤ _ := sum_le_sum_of_subset sub
  have b2 := budget 2
  have bq := budget q
  rw [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,Nat.prime_two.factorization,
    Finsupp.single_eq_same] at b2
  rw [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,Nat.prime_two.factorization,
    Finsupp.single_eq_of_ne q2,zero_add] at bq
  exact cubicBound.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by simpa [b,add_comm] using b2)) bq)

/-- Every label in the assigned sink set divides the part of the repeated core coprime to q. -/
theorem odd_core_count {n q c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime)
    (q2 : q ≠ 2) (cp : c ≠ 0) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p ∈ n.primeFactors ∧ p≠2 ∧ n.factorization p=1 ∧ q ∣ p+1)
    (core : ∀ p ∈ S, ordCompl[2] (p+1) ∣ c) :
    2*S.card^3 ≤ 9*(ordCompl[q] c).divisors.card*(n.factorization 2+1)*n.factorization q := by
  have inc : S.image (fun p => ordCompl[q] (ordCompl[2] (p+1))) ⊆ (ordCompl[q] c).divisors := by
    intro w hw
    obtain ⟨p,pm,rfl⟩ := mem_image.mp hw
    apply Nat.mem_divisors.mpr
    refine ⟨Nat.dvd_ordCompl_of_dvd_not_dvd ((Nat.ordCompl_dvd _ q).trans (core p pm)) ?_,
      (Nat.ordCompl_pos q cp).ne'⟩
    exact Nat.not_dvd_ordCompl hq (Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)).ne'
  exact (donor_count hn hq q2 S hs).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_le_card inc))))

/-- Number of distinct cofactors occurring among all counted suppliers. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p+1) ∧ ordCompl[2] (p+1) ∣ c)
    let D := T.filter (fun p => q ∣ p+1)
    let w := fun p : ℕ => ordCompl[q] (ordCompl[2] (p+1))
    4 ≤ S.card → q ∈ R → 4 ≤ n.factorization 2 →
    2*D.card^3 ≤ 9*(ordCompl[q] c).divisors.card*(n.factorization 2+1)*n.factorization q →
    (D.image w).card ≤ C

/-- Multiplicity in a single cofactor class with large mean exponents. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p+1) ∧ ordCompl[2] (p+1) ∣ c)
    let D := T.filter (fun p => q ∣ p+1)
    let w := fun p : ℕ => ordCompl[q] (ordCompl[2] (p+1))
    4 ≤ S.card → q ∈ R → 4 ≤ n.factorization 2 →
    ∀ v ∈ D.image w,
    let F := D.filter (fun p => w p=v)
    let A := ∑ p ∈ F, (p+1).factorization 2
    let E := ∑ p ∈ F, (p+1).factorization q
    2*F.card^3 ≤ 9*A*E → q*F.card^2 < A*E → F.card ≤ C

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro distinct repeated q qp q2
  obtain ⟨C,labels⟩ := distinct q qp q2
  obtain ⟨B,fibers⟩ := repeated q qp q2
  refine ⟨C*(max (9*q/2) B),?_⟩
  intro n hn
  dsimp only
  intro four qm phase
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p=1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p≠1)
  let c := ∏ r ∈ R, r^n.factorization r
  let T := S.filter (fun p => 1<ordCompl[2] (p+1) ∧ ordCompl[2] (p+1) ∣ c)
  let D := T.filter (fun p => q∣p+1)
  let w (p : ℕ) := ordCompl[q] (ordCompl[2] (p+1))
  have simple (p : ℕ) (pm : p∈D) : p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1 ∧ q∣p+1 := by
    obtain ⟨tm,dv⟩ := mem_filter.mp pm
    have sm := (mem_filter.mp tm).1
    obtain ⟨pn,p2,pv⟩ := mem_filter.mp sm
    exact ⟨pn,p2,pv,dv⟩
  have cp : c ≠ 0 := by
    apply Nat.ne_of_gt
    apply Finset.prod_pos
    intro p pm
    exact pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp pm).1).pos _
  have core (p : ℕ) (pm : p∈D) : ordCompl[2] (p+1) ∣ c := (mem_filter.mp (mem_filter.mp pm).1).2.2
  have lab : (D.image w).card ≤ C := labels n hn four qm phase (odd_core_count hn qp q2 cp D simple core)
  have bound (v : ℕ) (vm : v ∈ D.image w) : (D.filter (fun p => w p=v)).card ≤ max (9*q/2) B := by
    let F := D.filter (fun p => w p=v)
    let A := ∑ p ∈ F, (p+1).factorization 2
    let E := ∑ p ∈ F, (p+1).factorization q
    let m := F.card
    have one : (F.image w).card ≤ 1 := by
      have sub : F.image w ⊆ {v} := by
        intro t ht
        obtain ⟨p,pm,rfl⟩ := mem_image.mp ht
        exact mem_singleton.mpr (mem_filter.mp pm).2
      simpa using card_le_card sub
    have mc := donor_coordinates qp q2 F (fun p pm => simple p (mem_filter.mp pm).1)
    change 2*m^3 ≤ 9*(F.image w).card*A*E at mc
    have sharp : 2*m^3 ≤ 9*A*E := mc.trans (by
      simpa using Nat.mul_le_mul_right E (Nat.mul_le_mul_right A (Nat.mul_le_mul_left 9 one)))
    change m ≤ max (9*q/2) B
    by_cases big : q*m^2 < A*E
    · exact (fibers n hn four qm phase v vm sharp big).trans (le_max_right _ _)
    · have low : A*E ≤ q*m^2 := by omega
      by_cases zero : m=0
      · rw [zero]; exact Nat.zero_le _
      have two : 2*m ≤ 9*q := by
        have eqn : m^2*(2*m) ≤ m^2*(9*q) := by nlinarith only [sharp,low]
        exact Nat.le_of_mul_le_mul_left eqn (pow_pos (Nat.pos_of_ne_zero zero) _)
      exact (show m ≤ 9*q/2 by omega).trans (le_max_left _ _)
  change D.card ≤ C*(max (9*q/2) B)
  calc
    _ = ∑ v ∈ D.image w, (D.filter (fun p => w p=v)).card := card_eq_sum_card_image w D
    _ ≤ ∑ _v ∈ D.image w, max (9*q/2) B := Finset.sum_le_sum bound
    _ = (D.image w).card*max (9*q/2) B := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ lab

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H2_R1_H1_R2
