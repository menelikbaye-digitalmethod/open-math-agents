import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1
import Mathlib

/-!
# Repeated odd primes in the double-supplier branch

The set of repeated odd primes has at least five elements. For every
large seed prime z, the other repeated primes carry positive reciprocal
mass even after 5 and, when present, 7 are removed.

The proof uses the ancestor's inequality for paths of simple primes
(master_gen). At each endpoint q, both (q+1)/2 and q+1 are smooth over
the repeated primes and 2. Their residues modulo three are different.
Charging these disjoint sets to the finite-prime Euler product gives a
certificate for excluding small sets of repeated primes. The final
finite check uses smooth integers only up to 400.

The outgoing component of 5 supplies an odd prime whose fourth power
is not one modulo 25, distinct from every incoming double supplier
specified in the parent. A possibly different prime has an exact dyadic
order and, at low levels and even multiplicity, needs a second odd source.
-/
-- Credit: @meteorite6

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H2_R2
open Finset

theorem smooth_mass (S T : Finset ℕ) (pr : ∀ p ∈ S, p.Prime)
    (smooth : ∀ m ∈ T, m ∈ Nat.factoredNumbers S) :
    (∑ m ∈ T, 1/(m:ℚ)) ≤ ∏ p ∈ S, (p:ℚ)/(p-1) := by
  let f (n : ℕ) : ℝ := (n:ℝ)⁻¹
  have one : f 1=1 := by simp [f]
  have mult {m n : ℕ} (_ : m.Coprime n) : f (m*n)=f m*f n := by simp [f,mul_comm]
  have geo {p : ℕ} (hp : p.Prime) : HasSum (fun k : ℕ => f (p^k)) ((p:ℝ)/(p-1)) := by
    have ph : (1:ℝ)<p := by exact_mod_cast hp.one_lt
    have ratio : (p:ℝ)⁻¹<1 := (inv_lt_one₀ (by linarith)).mpr ph
    have series := hasSum_geometric_of_lt_one (by positivity : 0≤(p:ℝ)⁻¹) ratio
    convert series using 1
    · ext k; simp [f]
    · field_simp
  have localSum {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => ‖f (p^k)‖) := by
    simpa [f,Real.norm_eq_abs] using (geo hp).summable
  have all := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    one (fun h => mult h) (fun hp => localSum hp) S).2
  let emb : T ↪ Nat.factoredNumbers S :=
    ⟨fun x => ⟨x.val,smooth x.val x.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun v : Nat.factoredNumbers S => v.val) h)⟩
  have bound := sum_le_hasSum (T.attach.map emb) (fun i _ => by dsimp [f]; positivity) all
  rw [sum_map] at bound
  change (∑ x ∈ T.attach, f x.val) ≤ _ at bound
  rw [sum_attach,filter_true_of_mem pr] at bound
  have eq : (∏ p ∈ S, ∑' k : ℕ, f (p^k)) = ∏ p ∈ S, (p:ℝ)/(p-1) :=
    prod_congr rfl fun p hp => (geo (pr p hp)).tsum_eq
  rw [eq] at bound
  have lift : ((∑ m ∈ T, 1/(m:ℚ) : ℚ):ℝ) ≤ ((∏ p ∈ S, (p:ℚ)/(p-1) : ℚ):ℝ) := by
    push_cast
    simpa only [f,one_div] using bound
  exact_mod_cast lift

/-- Both the halves and the full successors of the endpoints are smooth.
Their residues modulo three make the two images disjoint. -/
theorem sample_mass {S L T : Finset ℕ} (sprime : ∀ p ∈ S, p.Prime)
    (sodd : 2 ∉ S)
    (leaf : ∀ p ∈ L, p.Prime ∧ p≠2 ∧ p≠7 ∧ p%3=1 ∧
      ∀ r : ℕ, r.Prime → r≠2 → r ∣ p+1 → r∈S)
    (holes : ∀ x ∈ T, x ∈ Nat.factoredNumbers (insert 2 S))
    (misses : ∀ p ∈ L, (p+1)/2∉T ∧ p+1∉T) :
    (∑ x ∈ T,1/(x:ℚ)) + 3*(∑ p ∈ L, 1/((p:ℚ)+1)) ≤
      2*∏ p ∈ S, (p:ℚ)/(p-1) := by
  classical
  let A := L.image (fun p => (p+1)/2)
  let B := L.image (fun p => p+1)
  let U := insert 2 S
  have even (p) (h : p∈L) : (p+1)/2*2 = p+1 := by
    have o := Nat.odd_iff.mp ((leaf p h).1.odd_of_ne_two (leaf p h).2.1)
    omega
  have dis : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro x ax bx
    obtain ⟨p,hp,eq⟩ := mem_image.mp ax
    obtain ⟨r,hr,eq'⟩ := mem_image.mp bx
    have ep := even p hp
    have pp := (leaf p hp).2.2.2.1
    have rr := (leaf r hr).2.2.2.1
    omega
  have away : Disjoint T (A∪B) := by
    refine disjoint_left.mpr ?_
    intro x hx hx'
    rcases mem_union.mp hx' with ha|hb
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp ha; exact (misses p hp).1 hx
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hb; exact (misses p hp).2 hx
  have sm (p) (hp : p∈L) : p+1 ∈ Nat.factoredNumbers U := by
    apply Nat.mem_factoredNumbers'.mpr
    intro r pr dr
    by_cases two : r=2
    · exact mem_insert.mpr (Or.inl two)
    · exact mem_insert_of_mem ((leaf p hp).2.2.2.2 r pr two dr)
  have cap := smooth_mass U (T∪(A∪B)) (fun p hp => by
    rcases mem_insert.mp hp with rfl|h; exact Nat.prime_two; exact sprime p h) (by
    intro x hx
    rcases mem_union.mp hx with ht|hx
    · exact holes x ht
    rcases mem_union.mp hx with ax|bx
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp ax
      exact Nat.mem_factoredNumbers_of_dvd (sm p hp) ⟨2, (even p hp).symm⟩
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp bx; exact sm p hp)
  have aweight : (∑ x ∈ A, 1/(x:ℚ)) = 2*∑ p ∈ L, 1/((p:ℚ)+1) := by
    rw [mul_sum]
    refine (sum_image (fun p hp q hq eq => by have := even p hp; have := even q hq; omega)).trans ?_
    apply sum_congr rfl
    intro p hp
    have h : (((p+1)/2:ℕ):ℚ)*2=(p:ℚ)+1 := by exact_mod_cast even p hp
    have g : (0:ℚ)< (p:ℚ)+1 := by positivity
    have v : (0:ℚ)< ((p+1)/2:ℕ) := by linarith
    field_simp
    linarith
  have bweight : (∑ x ∈ B, 1/(x:ℚ)) = ∑ p ∈ L, 1/((p:ℚ)+1) := by
    rw [show B=L.image (fun p=>p+1) from rfl,sum_image (fun p _ q _ e => by omega)]
    simp
  rw [sum_union away,sum_union dis,aweight,bweight,show U=insert 2 S from rfl,prod_insert sodd,
    show ((2:ℕ):ℚ)/(((2:ℕ):ℚ)-1)=2 by norm_num] at cap
  linarith

theorem product_deficit {ι : Type*} (F : Finset ι) (v : ι → ℚ)
    (range : ∀ i ∈ F, 0 ≤ v i ∧ v i ≤ 1) :
    1-∑ i ∈ F,v i ≤ ∏ i ∈ F,(1-v i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert p F hp ih =>
    have own := range p (mem_insert_self ..)
    have rest (x) (hx : x∈F) := range x (mem_insert_of_mem hx)
    have nn := Finset.sum_nonneg (fun x hx => (rest x hx).1)
    have lower := mul_le_mul_of_nonneg_left (ih rest) (sub_nonneg.mpr own.2)
    rw [sum_insert hp,prod_insert hp]
    nlinarith [mul_nonneg own.1 nn]


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance master_gen one_add_le_B)

/-- A finite certificate: excluded smooth integers bound the room available
to prime endpoints, irrespective of their sizes. -/
theorem sample_pressure {n : ℕ} {S T E : Finset ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n)
    (height : 8 ≤ n.factorization 2) (seven : n.factorization 7≠1)
    (simple : ∀ p ∈ n.primeFactors, p≠2 → n.factorization p=1 → p%3=1)
    (proper : ∀ p∈E, 1<p)
    (holes : ∀ t∈T, t∈Nat.factoredNumbers (insert 2 S))
    (miss : ∀ p : ℕ, p.Prime → p≠2 → p≠7 → p%3=1 → p∉E → (p+1)/2∉T ∧ p+1∉T) :
    2+(4/3)*(∑ t ∈ T,1/(t:ℚ)) ≤
      (8/3)*(∏ p ∈ S,(p:ℚ)/(p-1))+(257/256)*(∏ p ∈ S,(1+1/(p:ℚ)^2))*(∏ p ∈ E,((p:ℚ)+1)/(p-1)) := by
  classical
  have nz := up.2.ne'
  have pr (p) (hp : p∈S) := ((spec p).mp hp).1
  have mem (p) (hp : p∈S) : p∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨pr p hp,(dvd_pow_self p (by decide : (2:ℕ)≠0)).trans ((spec p).mp hp).2.2,nz⟩
  have two (p) (hp : p∈S) : 2 ≤ n.factorization p :=
    ((pr p hp).pow_dvd_iff_le_factorization nz).mp ((spec p).mp hp).2.2
  have sim (p) (pf : p∈n.primeFactors) (p2 : p≠2) (out : p∉S) : n.factorization p=1 := by
    have pp := Nat.prime_of_mem_primeFactors pf
    have pos := pp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors pf)
    have lt : ¬2≤n.factorization p := fun h =>
      out ((spec p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization nz).mpr h⟩)
    omega
  let P := (n.primeFactors.erase 2).filter (fun p => p∉S)
  have pin (p) (hp : p∈P) : p ∈ n.primeFactors ∧ p ≠ 2 ∧ p∉S := by
    obtain ⟨h,hs⟩ := mem_filter.mp hp
    exact ⟨(mem_erase.mp h).2,(mem_erase.mp h).1,hs⟩
  have pp (p) (hp : p∈P) := And.intro (Nat.prime_of_mem_primeFactors (pin p hp).1) (pin p hp).2.1
  have same : (n.primeFactors.erase 2).filter (fun p => p∈S) = S :=
    subset_antisymm (fun _ h => (mem_filter.mp h).2) (fun p hp =>
      mem_filter.mpr ⟨mem_erase.mpr ⟨((spec p).mp hp).2.1,mem p hp⟩,hp⟩)
  have eq := kernel_balance up (Nat.dvd_of_factorization_pos (by omega : n.factorization 2≠0)) sim
  rw [same] at eq
  let K := ∏ p ∈ S,p^n.factorization p
  let K' := ∏ p ∈ S,(1+p^n.factorization p)
  have core (p : ℕ) (prime : p.Prime) (dv : p∣K) : p∈S := by
    obtain ⟨q,hq,d⟩ := (Prime.dvd_finsetProd_iff prime.prime _).mp dv
    exact (Nat.prime_dvd_prime_iff_eq prime (pr q hq)).mp (prime.dvd_of_dvd_pow d) ▸ hq
  have Kpos : 0<K := prod_pos fun p hp => pow_pos (pr p hp).pos _
  let W (p : ℕ) := ((p:ℚ)+1)/(p-1)
  obtain ⟨allLeaves,sub,endpoints,fullPressure⟩ := master_gen (P:=P) pp core Kpos (K':=K') eq W
    (fun p hp => ⟨one_add_le_B (pp p hp).1.two_le,le_rfl⟩)
    (fun _ _ _ _ _ _ h => False.elim (h rfl))
  let L := allLeaves\E
  have subset : L⊆allLeaves := sdiff_subset
  have shape (p) (hp : p∈L) := pin p (sub (subset hp))
  have wone (p) (hp : p∈E) : 1 ≤ W p := by
    have gt : (1:ℚ)<p := by exact_mod_cast proper p hp
    apply (le_div_iff₀ (by linarith)).mpr; linarith
  have we : (∏ p ∈ allLeaves∩E,W p) ≤ ∏ p ∈ E,W p :=
    prod_le_prod_of_subset_of_one_le inter_subset_right (fun p h => (wone p (mem_inter.mp h).2).trans' (by norm_num))
      (fun p h _ => wone p h)
  have wL : 0 ≤ ∏ p ∈ L,W p := prod_nonneg fun p hp => by
    have high : (1:ℚ)<p := by exact_mod_cast (pp p (sub (subset hp))).1.one_lt
    exact div_nonneg (by positivity) (by linarith)
  have wE : 0 ≤ ∏ p ∈ E,W p := prod_nonneg fun p hp => (wone p hp).trans' (by norm_num)
  have split := prod_inter_mul_prod_sdiff allLeaves E W
  change (∏ p ∈ allLeaves∩E,W p)*(∏ p ∈ L,W p) = _ at split
  rw [←split] at fullPressure
  have pk : (0:ℚ) ≤ (1+1/(2:ℚ)^n.factorization 2)*(K'/K) :=
    mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have large := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right we wL) pk
  have pressure := fullPressure.trans large
  rw [←mul_assoc _ (∏ p ∈ E,W p)] at pressure
  have data (p) (hp : p∈L) : p.Prime ∧ p≠2 ∧ p≠7 ∧ p%3=1 ∧
      ∀ r : ℕ, r.Prime → r≠2 → r∣p+1 → r∈S := by
    obtain ⟨pF,p2,out⟩ := shape p hp
    have ex := sim p pF p2 out
    exact ⟨Nat.prime_of_mem_primeFactors pF,p2,fun h => seven (h ▸ ex),simple p pF p2 ex,endpoints p (subset hp)⟩
  have mass := sample_mass pr (fun h => ((spec 2).mp h).2.1 rfl) data holes
    (fun p hp => miss p (data p hp).1 (data p hp).2.1 (data p hp).2.2.1 (data p hp).2.2.2.1 (mem_sdiff.mp hp).2)
  let v (p : ℕ) := 2*(1/((p:ℚ)+1))
  have vrange (p) (hp : p∈L) : 0 ≤ v p ∧ v p ≤ 1 := by
    have ph : (2:ℚ) ≤ p := by exact_mod_cast (data p hp).1.two_le
    dsimp [v]; constructor
    · positivity
    · rw [mul_one_div,div_le_one (by positivity)]; linarith
  have deficit := product_deficit L v vrange
  change 1-(∑ p ∈ L, 2*(1/((p:ℚ)+1))) ≤ _ at deficit
  rw [←mul_sum] at deficit
  have identity : (∏ p ∈ L,W p)*(∏ p ∈ L,(1-v p))=1 := by
    rw [←prod_mul_distrib]
    apply prod_eq_one
    intro p hp
    have ph : (2:ℚ) ≤ p := by exact_mod_cast (data p hp).1.two_le
    dsimp [W,v]
    field_simp [show (p:ℚ)-1≠0 by linarith,show (p:ℚ)+1≠0 by linarith]
    ring
  have Dpos : 0 ≤ ∏ p ∈ L,(1-v p) := prod_nonneg (fun p hp => sub_nonneg.mpr (vrange p hp).2)
  have scaled := mul_le_mul_of_nonneg_right pressure Dpos
  rw [mul_assoc _ (∏ p ∈ L,W p),identity,mul_one] at scaled
  have ratio : (K':ℚ)/K ≤ ∏ p ∈ S,(1+1/(p:ℚ)^2) := by
    have fact : (K':ℚ)/K = ∏ p ∈ S,(1+1/(p:ℚ)^n.factorization p) := by
      dsimp [K,K']; push_cast
      rw [←prod_div_distrib]
      apply prod_congr rfl
      intro p hp
      have pn : (p:ℚ)≠0 := by exact_mod_cast (pr p hp).ne_zero
      field_simp; ring
    rw [fact]
    apply prod_le_prod (fun p _ => by positivity)
    intro p hp
    have pos : (1:ℚ) < p := by exact_mod_cast (pr p hp).one_lt
    linarith only [one_div_le_one_div_of_le (by positivity : 0<(p:ℚ)^2)
      (pow_le_pow_right₀ pos.le (two p hp))]
  have binary : 1+1/(2:ℚ)^n.factorization 2 ≤ 257/256 := by
    have big : (256:ℚ) ≤ (2:ℚ)^n.factorization 2 := by
      calc _ = (2:ℚ)^8 := by norm_num
           _ ≤ _ := pow_le_pow_right₀ (by norm_num) height
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<256) big]
  have cap := mul_le_mul binary ratio (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
  have scaledCap := mul_le_mul_of_nonneg_right cap wE
  change _ ≤ _+(257/256)*(∏ p ∈ S,(1+1/(p:ℚ)^2))*(∏ p ∈ E,W p)
  linarith



/-- Turn a finite list of missing smooth terms into a bound for the
reciprocal sum away from the named primes and the large seed prime. -/
theorem outside_sample {n z : ℕ} {S B T E : Finset ℕ} {δ : ℚ}
    (up : Erdos1052.IsUnitaryPerfect n) (spec : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (height : 8≤n.factorization 2) (seven : n.factorization 7≠1)
    (simple : ∀ p ∈ n.primeFactors, p≠2 → n.factorization p=1 → p%3=1)
    (sub : B⊆S) (zs : z∈S) (zb : z∉B) (big : 257≤z) (δlt : δ<1)
    (proper : ∀ p∈E, 1<p)
    (smooth : ∀ t∈T, t∈Nat.factoredNumbers (insert 2 B))
    (blocked : ∀ t∈T, (¬ ((2*t-1).Prime ∧ 2*t-1≠2 ∧ 2*t-1≠7 ∧ (2*t-1)%3=1 ∧ 2*t-1∉E)) ∧
      ¬ ((t-1).Prime ∧ t-1≠2 ∧ t-1≠7 ∧ (t-1)%3=1 ∧ t-1∉E))
    (gap : ((8/3)*(∏ p∈B,(p:ℚ)/(p-1)) + (257/256)*(∏ p∈B,(1+1/(p:ℚ)^2))*(∏ p∈E,((p:ℚ)+1)/(p-1))) *
      ((257/256)/(1-δ)) < 2+(4/3)*(∑ t∈T,1/(t:ℚ))) :
    δ < ∑ p ∈ (S\B).erase z,1/(p:ℚ) := by
  classical
  have holes (t) (ht : t∈T) : t∈Nat.factoredNumbers (insert 2 S) := by
    have sm := smooth t ht
    exact ⟨sm.1,fun r hr => (insert_subset_insert 2 sub) (sm.2 r hr)⟩
  have miss (p : ℕ) (pr : p.Prime) (p2 : p≠2) (p7 : p≠7) (p3 : p%3=1) (out : p∉E) :
      (p+1)/2∉T ∧ p+1∉T := by
    have po := Nat.odd_iff.mp (pr.odd_of_ne_two p2)
    have adm : p.Prime ∧ p≠2 ∧ p≠7 ∧ p%3=1 ∧ p∉E := ⟨pr,p2,p7,p3,out⟩
    exact ⟨fun h => (blocked _ h).1 (by rw [show 2*((p+1)/2)-1=p by omega]; exact adm),
      fun h => (blocked _ h).2 (by simpa using adm)⟩
  have pressure := sample_pressure up spec height seven simple proper holes miss
  let A (p : ℕ) := (p:ℚ)/(p-1)
  let U (p : ℕ) := 1+1/(p:ℚ)^2
  let R := (S\B).erase z
  have gt (p) (hp : p∈S) : (1:ℚ)<p := by exact_mod_cast ((spec p).mp hp).1.one_lt
  have outside (p) (hp : p∈R) : p∈S := (mem_sdiff.mp (mem_of_mem_erase hp)).1
  have pos (p) (hp : p∈S) : 0 ≤ A p := div_nonneg (Nat.cast_nonneg _) (by linarith [gt p hp])
  have nonnegB : 0 ≤ ∏ p ∈ B,U p := prod_nonneg fun p _ => by dsimp [U]; positivity
  have nonnegA : 0 ≤ ∏ p ∈ B,A p := prod_nonneg fun p h => pos p (sub h)
  have nonnegR : 0 ≤ ∏ p ∈ R,A p := prod_nonneg fun p h => pos p (outside p h)
  have id : (∏ p ∈ R,A p)*(∏ p ∈ R,(1-1/(p:ℚ)))=1 := by
    rw [←prod_mul_distrib]; apply prod_eq_one
    intro p hp
    have high := gt p (outside p hp)
    dsimp [A]
    field_simp [show (p:ℚ)-1≠0 by linarith,show (p:ℚ)≠0 by linarith]
  by_contra! small
  have deficit := product_deficit R (fun p => 1/(p:ℚ)) (fun p hp =>
    ⟨by positivity,(div_le_one (by linarith [gt p (outside p hp)])).mpr (gt p (outside p hp)).le⟩)
  change (∑ p ∈ R,1/(p:ℚ)) ≤ δ at small
  have lower : 1-δ ≤ ∏ p ∈ R,(1-1/(p:ℚ)) := by linarith
  have rc : (∏ p ∈ R,A p) ≤ 1/(1-δ) := by
    apply (le_div_iff₀ (by linarith)).mpr
    linarith [mul_le_mul_of_nonneg_left lower nonnegR]
  have zq : (257:ℚ)≤z := by exact_mod_cast big
  have za : A z ≤ 257/256 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have cap : (∏ p ∈ S\B,A p) ≤ (257/256)/(1-δ) := by
    rw [←mul_prod_erase (S\B) A (mem_sdiff.mpr ⟨zs,zb⟩)]
    simpa only [mul_one_div] using mul_le_mul za rc nonnegR (by norm_num)
  have comp (p) (hp : p∈S) : U p≤A p := by
    have high := gt p hp
    have pw : (p:ℚ)-1≤(p:ℚ)^2 := by nlinarith [sq_nonneg ((p:ℚ)-1)]
    have inv := one_div_le_one_div_of_le (show 0<(p:ℚ)-1 by linarith) pw
    calc U p ≤ 1+1/((p:ℚ)-1) := by dsimp [U]; linarith
         _ = A p := by dsimp [A]; field_simp [show (p:ℚ)-1≠0 by linarith]; ring
  have capU := (prod_le_prod (s:=S\B) (fun p _ => by dsimp [U]; positivity : ∀ p ∈ S\B, 0≤U p)
    (fun p hp => comp p (mem_sdiff.mp hp).1)).trans cap
  let weight := ∏ p ∈ E, ((p:ℚ)+1)/(p-1)
  have wpos : 0≤weight := prod_nonneg fun p hp => by
    have high : (1:ℚ)<p := by exact_mod_cast proper p hp
    exact div_nonneg (by positivity) (by linarith)
  change _ ≤ 8/3*(∏ p ∈ S,A p)+257/256*(∏ p ∈ S,U p)*weight at pressure
  rw [←prod_sdiff (f:=A) sub,←prod_sdiff (f:=U) sub] at pressure
  change (8/3*(∏ p ∈ B,A p)+257/256*(∏ p ∈ B,U p)*weight)*_ < _ at gap
  linarith [mul_le_mul_of_nonneg_right cap nonnegA,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right capU nonnegB) wpos]

theorem mass_off_five {n z : ℕ} {S : Finset ℕ}
    (up : Erdos1052.IsUnitaryPerfect n) (spec : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (height : 8≤n.factorization 2) (seven : n.factorization 7≠1)
    (simple : ∀ p ∈ n.primeFactors, p≠2 → n.factorization p=1 → p%3=1)
    (five : 5∈S) (zs : z∈S) (big : 257≤z) :
    (1/11:ℚ) < ∑ p ∈ (S\{5}).erase z,1/(p:ℚ) := by
  apply outside_sample (E:=∅) (B:={5}) (T:={1,2,4,5,8,25,50,125}) up spec height seven simple
    (singleton_subset_iff.mpr five) zs (by simp; omega) big (by norm_num)
  all_goals decide +kernel

theorem small_prime_of_mass {R : Finset ℕ} {d : ℕ} (hd : 0<d)
    (mass : 1/(d:ℚ) < ∑ p ∈ R,1/(p:ℚ)) :
    ∃ p∈R, p < d*R.card := by
  have dq : (0:ℚ)<d := by exact_mod_cast hd
  have positive : 0<(R.card:ℚ) := by
    by_contra! zero
    have hc : R.card=0 := by exact_mod_cast (le_antisymm zero (Nat.cast_nonneg _))
    rw [card_eq_zero.mp hc,sum_empty] at mass
    exact (by positivity : (0:ℚ)≤1/d).not_gt mass
  by_contra! none
  have bound := Finset.sum_le_sum (s:=R) (f:=fun p : ℕ => 1/(p:ℚ)) (g:=fun _ => 1/((d:ℚ)*R.card))
    (fun p hp => one_div_le_one_div_of_le (mul_pos dq positive) (by exact_mod_cast none p hp))
  rw [sum_const,nsmul_eq_mul] at bound
  have val : (R.card:ℚ)*(1/((d:ℚ)*R.card))=1/d := by field_simp
  rw [val] at bound
  exact mass.not_ge bound

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem finite_screen {n z d : ℕ} {B S : Finset ℕ}
    (up : Erdos1052.IsUnitaryPerfect n) (spec : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (height : 8≤n.factorization 2) (seven : n.factorization 7≠1)
    (simple : ∀ p ∈ n.primeFactors, p≠2 → n.factorization p=1 → p%3=1)
    (sub : B⊆S) (zs : z∈S) (zb : z∉B) (big : 257≤z)
    (config : (d=29 ∧ ∃ p∈({7,11,13,17,19}:Finset ℕ), B={5,p}) ∨
      (d=5000 ∧ ∃ p∈({7,11,13,17,19}:Finset ℕ), ∃ q∈({7,11,13,17,19,23}:Finset ℕ),
        p≠q ∧ B={5,p,q})) :
    1/(d:ℚ) < ∑ p ∈ (S\B).erase z,1/(p:ℚ) := by
  let E : Finset ℕ := {13,19,31}
  let allowed (p : ℕ) := p.Prime ∧ p≠2 ∧ p≠7 ∧ p%3=1 ∧ p∉E
  let holes (b : Finset ℕ) := (Finset.range 401).filter (fun t =>
    t∈Nat.factoredNumbers (insert 2 b) ∧ ¬allowed (2*t-1) ∧ ¬allowed (t-1))
  let works (b : Finset ℕ) (k : ℕ) :=
    ((8/3)*(∏ p∈b,(p:ℚ)/(p-1)) + (257/256)*(∏ p∈b,(1+1/(p:ℚ)^2))*
      (∏ p∈E,((p:ℚ)+1)/(p-1))) * ((257/256)/(1-1/(k:ℚ))) <
      2+(4/3)*(∑ t∈holes b,1/(t:ℚ))
  have gap : works B d := by
    rcases config with ⟨rfl,p,hp,rfl⟩ | ⟨rfl,p,hp,q,hq,ne,rfl⟩
    · have tab : ∀ p∈({7,11,13,17,19}:Finset ℕ), works {5,p} 29 := by decide +kernel
      exact tab p hp
    · have tab : ∀ p∈({7,11,13,17,19}:Finset ℕ), ∀ q∈({7,11,13,17,19,23}:Finset ℕ),
          p≠q → works {5,p,q} 5000 := by decide +kernel
      exact tab p hp q hq ne
  have lt : 1/(d:ℚ)<1 := by rcases config with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  exact outside_sample (E:=E) (B:=B) (T:=holes B) up spec height seven simple sub zs zb big lt
    (by decide +kernel) (fun _ ht => (mem_filter.mp ht).2.1)
    (fun _ ht => (mem_filter.mp ht).2.2) gap

theorem at_least_five {n z : ℕ} {S : Finset ℕ}
    (up : Erdos1052.IsUnitaryPerfect n) (spec : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (height : 8≤n.factorization 2) (seven : n.factorization 7≠1) (n3 : ¬3∣n)
    (simple : ∀ p ∈ n.primeFactors, p≠2 → n.factorization p=1 → p%3=1)
    (five : 5∈S) (zs : z∈S) (big : 257≤z) : 5≤S.card := by
  classical
  by_contra! few
  let R := (S\{5}).erase z
  have sub5 : ({5}:Finset ℕ)⊆S := singleton_subset_iff.mpr five
  have z5 : z∈S\({5}:Finset ℕ) := mem_sdiff.mpr ⟨zs,by simp; omega⟩
  have c5 := card_sdiff_of_subset sub5
  rw [card_singleton] at c5
  have cr := card_erase_of_mem z5
  have Rbound : R.card≤2 := by change ((S\{5}).erase z).card≤2; omega
  have mass := mass_off_five up spec height seven simple five zs big
  obtain ⟨p,hp,lp⟩ := small_prime_of_mass (R:=R) (by decide : 0<11) mass
  obtain ⟨ps,p5⟩ := mem_sdiff.mp (mem_of_mem_erase hp)
  have psmall : p<22 := by omega
  have screen (v : ℕ) (vs : v∈S) (v5 : v≠5) (hv : v<29) :
      v∈({7,11,13,17,19,23}:Finset ℕ) := by
    obtain ⟨vpr,v2,vd⟩ := (spec v).mp vs
    have v3 : v≠3 := fun eq => n3 (eq ▸ (dvd_pow_self v (by decide : (2:ℕ)≠0)).trans vd)
    have t : ∀ i : Fin 29, i.val.Prime → i.val≠2 → i.val≠3 → i.val≠5 →
        i.val∈({7,11,13,17,19,23}:Finset ℕ) := by decide
    exact t ⟨v,hv⟩ vpr v2 v3 v5
  have pn5 : p≠5 := by simpa using p5
  have ptypes : p∈({7,11,13,17,19}:Finset ℕ) := by
    have t := screen p ps pn5 (by omega)
    simp only [mem_insert,mem_singleton] at t ⊢
    omega
  let B : Finset ℕ := {5,p}
  have bs : B⊆S := insert_subset five (singleton_subset_iff.mpr ps)
  have zb : z∉B := by simp [B]; omega
  have zrest := mem_sdiff.mpr ⟨zs,zb⟩
  have m2 := finite_screen up spec height seven simple bs zs zb big (Or.inl ⟨rfl,p,ptypes,rfl⟩)
  obtain ⟨q,hq,lq⟩ := small_prime_of_mass (by decide : 0<29) m2
  have cb : B.card=2 := by simp [B,Ne.symm pn5]
  have s2 := card_sdiff_of_subset bs
  have c2 := card_erase_of_mem zrest
  have qsmall : q<29 := by omega
  obtain ⟨qs,qb⟩ := mem_sdiff.mp (mem_of_mem_erase hq)
  have nn : q≠5 ∧ q≠p := by simpa [B] using qb
  have qtypes := screen q qs nn.1 qsmall
  let C : Finset ℕ := {5,p,q}
  have cs : C⊆S := insert_subset five (insert_subset ps (singleton_subset_iff.mpr qs))
  have zc : z∉C := by simp [C]; omega
  have zlast := mem_sdiff.mpr ⟨zs,zc⟩
  have m3 := finite_screen up spec height seven simple cs zs zc big
    (Or.inr ⟨rfl,p,ptypes,q,qtypes,nn.2.symm,rfl⟩)
  have cc : C.card=3 := by simp [C,Ne.symm pn5,nn.1.symm,nn.2.symm]
  have s3 := card_sdiff_of_subset cs
  have c3 := card_erase_of_mem zlast
  rw [card_eq_zero.mp (by omega : ((S\C).erase z).card=0),sum_empty] at m3
  norm_num at m3

theorem half_shape {e : ℕ} (he : 2≤e) :
    ∃ H : ℕ, 5^e+1=2*H ∧ Odd H ∧ H%25=13 := by
  have four := (show (5:ℕ)≡1 [MOD 4] by decide).pow e
  simp only [one_pow] at four
  change 5^e%4=1 at four
  obtain ⟨w,hw⟩ := (pow_dvd_pow 5 he : (25:ℕ)∣5^e)
  refine ⟨(5^e+1)/2,by omega,Nat.odd_iff.mpr (by omega),by omega⟩

theorem nonlifted_factor {H : ℕ} (res : H%25=13) :
    ∃ r ∈ H.primeFactors, r^4%25≠1 ∧ ¬5∣H.factorization r := by
  have nz : H≠0 := by omega
  have table : ∀ u : Fin 25, u.val%5≠0 → ((u.val:ℕ):ZMod 25)^20=1 := by decide +kernel
  by_contra! none
  have single (r) (hr : r∈H.primeFactors) : ((r:ZMod 25)^H.factorization r)^4=1 := by
    rw [←pow_mul,mul_comm,pow_mul]
    by_cases lift : r^4%25=1
    · have eq : (r:ZMod 25)^4=1 := by
        have v := (ZMod.natCast_eq_natCast_iff' (r^4) 1 25).mpr lift
        simpa using v
      rw [eq,one_pow]
    · obtain ⟨j,hj⟩ := none r hr lift
      have n5 : r%5≠0 := by
        intro hr5
        have dv := (Nat.dvd_of_mod_eq_zero hr5).trans (Nat.dvd_of_mem_primeFactors hr)
        omega
      have mod5 : (r%25)%5≠0 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 5∣25)]
      have per := table ⟨r%25,Nat.mod_lt r (by decide)⟩ mod5
      change (((r%25:ℕ):ZMod 25)^20)=1 at per
      rw [ZMod.natCast_mod] at per
      rw [hj,←pow_mul,show 4*(5*j)=20*j by ring,pow_mul,per,one_pow]
  have prod : (H:ZMod 25)^4=1 := by
    have eq := congrArg (Nat.cast : ℕ → ZMod 25) (Nat.prod_primeFactors_pow_factorization nz)
    push_cast at eq
    rw [eq,←prod_pow]
    exact prod_eq_one single
  rw [←ZMod.natCast_mod H 25,res] at prod
  exact (by decide : (13:ZMod 25)^4≠1) prod

theorem nonsquare_five (r : ℕ) : ¬IsSquare (r:ZMod 5) ↔ r%5=2 ∨ r%5=3 := by
  rw [←ZMod.natCast_mod r 5]
  have table : ∀ u : Fin 5, ¬IsSquare (u.val:ZMod 5) ↔ u.val=2 ∨ u.val=3 := by
    decide +kernel
  exact table ⟨r%5,Nat.mod_lt _ (by decide)⟩

theorem odd_nonresidue {H : ℕ} (res : H%25=13) :
    ∃ r ∈ H.primeFactors, (r%5=2 ∨ r%5=3) ∧ Odd (H.factorization r) := by
  have nz : H≠0 := by omega
  by_contra! none
  have hs : IsSquare (H:ZMod 5) := by
    have eq := congrArg (Nat.cast : ℕ → ZMod 5) (Nat.prod_primeFactors_pow_factorization nz)
    push_cast at eq
    rw [eq]
    apply Finset.isSquare_prod
    intro r hr
    by_cases square : IsSquare (r:ZMod 5)
    · exact square.pow _
    · exact (Nat.not_odd_iff_even.mp (none r hr ((nonsquare_five r).mp square))).isSquare_pow _
  have mod5 : H%5=3 := by omega
  exact ((nonsquare_five H).mpr (Or.inr mod5)) hs

/-- Exponents giving minus one in the same ring have identical two-adic levels. -/
theorem neg_level {R : Type*} [Ring R] {x : R} (nontriv : (-1:R)≠1)
    {a b : ℕ} (a0 : a≠0) (b0 : b≠0) (ha : x^a = -1) (hb : x^b = -1) :
    a.factorization 2=b.factorization 2 := by
  have compare {i j m u : ℕ} (mo : Odd m) (hi : x^(2^i*m) = -1)
      (hj : x^(2^j*u) = -1) : j ≤ i := by
    by_contra! lt
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le lt
    apply nontriv
    calc
      (-1:R) = (x^(2^j*u))^m := by rw [hj,mo.neg_one_pow]
      _ = (x^(2^i*m))^(2*(2^t*u)) := by
        rw [←pow_mul,←pow_mul,ht,pow_add,pow_succ]; congr 1; ring
      _ = 1 := by rw [hi,pow_mul]; norm_num
  have oddPart (v : ℕ) (hn : v≠0) : Odd (ordCompl[2] v) := by
    exact Nat.not_even_iff_odd.mp (fun h => Nat.not_dvd_ordCompl Nat.prime_two hn (even_iff_two_dvd.mp h))
  have left : x^(2^(a.factorization 2)*ordCompl[2] a) = -1 := by rwa [Nat.ordProj_mul_ordCompl_eq_self]
  have right : x^(2^(b.factorization 2)*ordCompl[2] b) = -1 := by rwa [Nat.ordProj_mul_ordCompl_eq_self]
  exact le_antisymm (compare (oddPart b b0) right left) (compare (oddPart a a0) left right)

theorem exact_order_level {e r : ℕ} (e0 : e≠0) (pr : r.Prime) (r2 : r≠2)
    (div : r∣5^e+1) (nr : r%5=2 ∨ r%5=3) :
    (r-1).factorization 2=e.factorization 2+1 := by
  let : Fact r.Prime := ⟨pr⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (2<r) := ⟨by have := pr.two_le; omega⟩
  have char5 := (legendreSym.eq_neg_one_iff' 5).mpr ((nonsquare_five r).mpr nr)
  have reciprocity := legendreSym.quadratic_reciprocity_one_mod_four (p:=5) (q:=r) (by decide) r2
  have charR : legendreSym r 5 = -1 := by simpa using reciprocity.trans char5
  have euler := legendreSym.eq_pow r 5
  rw [charR] at euler
  have neg : (5:ZMod r)^e = -1 := by
    have c := (ZMod.natCast_eq_zero_iff _ _).mpr div
    push_cast at c
    exact eq_neg_of_add_eq_zero_left c
  have halfPos : r/2≠0 := by have := pr.two_le; omega
  have levels := neg_level ZMod.neg_one_ne_one e0 halfPos neg (by simpa using euler.symm)
  have ro := Nat.odd_iff.mp (pr.odd_of_ne_two r2)
  rw [show r-1=r/2*2 by omega,Nat.factorization_mul halfPos (by decide),Finsupp.add_apply,←levels]
  rw [Nat.prime_two.factorization]; simp

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2
  (dvd_n_of_dvd_component two_pow_add_two_dvd_pred)

theorem second_source {n b r : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (base : b∈n.primeFactors) (prime : r.Prime) (r2 : r≠2)
    (has : Odd ((1+b^n.factorization b).factorization r)) (even : Even (n.factorization r)) :
    ∃ p ∈ n.primeFactors.erase b, Odd ((1+p^n.factorization p).factorization r) := by
  let f (p : ℕ) := (1+p^n.factorization p).factorization r
  have total := congrArg (fun d : ℕ => d.factorization r)
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul up)
  rw [Nat.factorization_prod_apply (fun p _ => by positivity),
    Nat.factorization_mul (by decide) up.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun h => r2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)),
    zero_add] at total
  have split := sum_erase_add _ f base
  change ∑ p ∈ n.primeFactors,f p = n.factorization r at total
  change Odd (f b) at has
  have parity : Odd (∑ p ∈ n.primeFactors.erase b,f p) := by
    obtain ⟨u,hu⟩ := has
    obtain ⟨v,hv⟩ := even
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨p,hp⟩ := card_pos.mp ((odd_sum_iff_odd_card_odd f).mp parity).pos
  exact ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

/-- Two outward witnesses, which may coincide. The first cannot be a
lifted double supplier. The second has the exact dyadic level. -/
theorem outward_data {n : ℕ} {S : Finset ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (five : 5∈S)
    (large : 488≤padicValNat 2 n) (eight : padicValNat 2 n%8=0) :
    (∃ r∈n.primeFactors, r≠2 ∧ r∣1+5^n.factorization 5 ∧
      r^4%25≠1 ∧ ¬5∣(1+5^n.factorization 5).factorization r) ∧
    (∃ r∈n.primeFactors, r≠2 ∧ (r%5=2 ∨ r%5=3) ∧
      Odd ((1+5^n.factorization 5).factorization r) ∧
      (r-1).factorization 2=(n.factorization 5).factorization 2+1 ∧
      ((n.factorization 5).factorization 2 ≤ (padicValNat 2 n).factorization 2 →
        ¬r∣2^padicValNat 2 n+1 ∧ (Even (n.factorization r) →
          ∃ p∈n.primeFactors, p≠2 ∧ p≠5 ∧ p≠r ∧ Odd ((1+p^n.factorization p).factorization r)))) := by
  let e := n.factorization 5
  let a := padicValNat 2 n
  have e2 : 2≤e := ((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization up.2.ne').mp ((spec 5).mp five).2.2
  have base := Nat.mem_primeFactors.mpr ⟨(show Nat.Prime 5 by decide),
    (dvd_pow_self 5 (by decide : (2:ℕ)≠0)).trans ((spec 5).mp five).2.2,up.2.ne'⟩
  obtain ⟨H,eq,ho,res⟩ := half_shape e2
  have heq : 1+5^e=2*H := (add_comm ..).trans eq
  have hn : H≠0 := by omega
  have facts (r) (hr : r∈H.primeFactors) :
      r∈n.primeFactors ∧ r≠2 ∧ r∣1+5^e ∧ (1+5^e).factorization r=H.factorization r := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hr
    have r2 : r≠2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr dv)
    have d : r∣1+5^e := heq ▸ (dv.trans (dvd_mul_left H 2))
    have rn := dvd_n_of_dvd_component up base pr r2 d
    refine ⟨Nat.mem_primeFactors.mpr ⟨pr,rn,up.2.ne'⟩,r2,d,?_⟩
    rw [heq,Nat.factorization_mul (by decide) hn,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun h => r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)),zero_add]
  obtain ⟨p,hp,pout,pv⟩ := nonlifted_factor res
  obtain ⟨pn,p2,pd,pe⟩ := facts p hp
  refine ⟨⟨p,pn,p2,pd,pout,pe.symm ▸ pv⟩,?_⟩
  obtain ⟨r,hr,nr,odd⟩ := odd_nonresidue res
  obtain ⟨rn,r2,dr,er⟩ := facts r hr
  have pr := Nat.prime_of_mem_primeFactors hr
  have lv := exact_order_level (by omega : e≠0) pr r2 (by simpa only [add_comm 1] using dr) nr
  have shiftOdd : Odd ((1+5^e).factorization r) := er.symm ▸ odd
  refine ⟨r,rn,r2,nr,shiftOdd,lv,?_⟩
  intro low
  have a0 : a≠0 := by dsimp [a]; omega
  have deep : 3≤a.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization a0).mp (Nat.dvd_of_mod_eq_zero eight : 8∣a)
  have noSeed : ¬r∣2^a+1 := by
    intro dvd
    have extension := two_pow_add_two_dvd_pred (t:=a.factorization 2) (by omega)
      (Nat.pos_of_ne_zero a0) (Nat.ordProj_dvd a 2) pr dvd
    have val := (Nat.prime_two.pow_dvd_iff_le_factorization (by have := pr.one_lt; omega : r-1≠0)).mp extension
    change e.factorization 2≤a.factorization 2 at low
    omega
  refine ⟨noSeed,?_⟩
  intro ev
  obtain ⟨u,hu,uo⟩ := second_source up base pr r2 shiftOdd ev
  obtain ⟨u5,un⟩ := mem_erase.mp hu
  have positive := uo.pos
  have sends := Nat.dvd_of_factorization_pos positive.ne'
  have u2 : u≠2 := by
    rintro rfl
    apply noSeed
    simpa only [a,Nat.factorization_def n Nat.prime_two,add_comm 1] using sends
  have ur : u≠r := by
    rintro rfl
    have rpow := dvd_pow_self u (pr.factorization_pos_of_dvd up.2.ne' (Nat.dvd_of_mem_primeFactors rn)).ne'
    exact pr.not_dvd_one ((Nat.dvd_add_left rpow).mp sends)
  exact ⟨u,un,u2,u5,ur,uo⟩

/-- Seven is absent; all repeated cores of size at most four have been eliminated. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    let a := padicValNat 2 n
    let e := n.factorization
    let F := n.primeFactors
    5 ≤ S.card →
    ¬ 3 ∣ n → a % 8 = 0 → 488 ≤ a →
    (∀ p ∈ F, p ≠ 2 → e p = 1 → p % 3 = 1) →
    (∀ q ∈ F, q % 3 = 2 → e q % 2 = 0) →
    F.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ F, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ e q) →
    (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ a → ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 →
      2 ^ (t + 2) ∣ q - 1) →
    (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ a + 1).factorization z) ∧
      ∃ q ∈ F, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q ^ e q).factorization z)) →
    (a % 16 = 8 → 257 ∈ S) →
    (a % 32 = 16 → 65537 ∈ S) →
    (a % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (a % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      (e 257 % 4 = 2 → 5 ∈ S) ∧
      (e 257 % 8 = 4 → 17 ∈ S) ∧
      (e 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (e 257 % 32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      (e 65537 % 4 = 2 → 5 ∈ S ∧ 8681 ∈ S) ∧
      (e 65537 % 8 = 4 → 17 ∈ S) ∧
      (e 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (e 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (e 641 % 16 = 8 → 17 ∈ S)) →
    5 ∈ S → e 7 ≠ 1 →
    (∃ q ∈ S, (q % 25 = 24 ∧ e q % 2 = 1) ∨
      ((q % 25 = 7 ∨ q % 25 = 18) ∧ e q % 4 = 2)) →
    ¬7∣n →
    (∀ z∈S, 257≤z → (1/11:ℚ) < ∑ p∈(S\{5}).erase z, 1/(p:ℚ)) →
    (∃ r∈F, r≠2 ∧ r∣1+5^(e 5) ∧ r^4%25≠1 ∧ ¬5∣(1+5^(e 5)).factorization r) →
    (∃ r∈F, r≠2 ∧ (r%5=2 ∨ r%5=3) ∧ Odd ((1+5^(e 5)).factorization r) ∧
      (r-1).factorization 2=(e 5).factorization 2+1 ∧
      ((e 5).factorization 2 ≤ a.factorization 2 → ¬r∣2^a+1 ∧
        (Even (e r) → ∃ p∈F, p≠2 ∧ p≠5 ∧ p≠r ∧ Odd ((1+p^(e p)).factorization r)))) → a ≤ A

/-- Seven is repeated; all repeated cores of size at most four have been eliminated. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    let a := padicValNat 2 n
    let e := n.factorization
    let F := n.primeFactors
    5 ≤ S.card →
    ¬ 3 ∣ n → a % 8 = 0 → 488 ≤ a →
    (∀ p ∈ F, p ≠ 2 → e p = 1 → p % 3 = 1) →
    (∀ q ∈ F, q % 3 = 2 → e q % 2 = 0) →
    F.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ F, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ e q) →
    (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ a → ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 →
      2 ^ (t + 2) ∣ q - 1) →
    (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ a + 1).factorization z) ∧
      ∃ q ∈ F, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q ^ e q).factorization z)) →
    (a % 16 = 8 → 257 ∈ S) →
    (a % 32 = 16 → 65537 ∈ S) →
    (a % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (a % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      (e 257 % 4 = 2 → 5 ∈ S) ∧
      (e 257 % 8 = 4 → 17 ∈ S) ∧
      (e 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (e 257 % 32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      (e 65537 % 4 = 2 → 5 ∈ S ∧ 8681 ∈ S) ∧
      (e 65537 % 8 = 4 → 17 ∈ S) ∧
      (e 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (e 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (e 641 % 16 = 8 → 17 ∈ S)) →
    5 ∈ S → e 7 ≠ 1 →
    (∃ q ∈ S, (q % 25 = 24 ∧ e q % 2 = 1) ∨
      ((q % 25 = 7 ∨ q % 25 = 18) ∧ e q % 4 = 2)) →
    7∈S →
    (∀ z∈S, 257≤z → (1/29:ℚ) < ∑ p∈(S\{5,7}).erase z, 1/(p:ℚ)) →
    (∃ r∈F, r≠2 ∧ r∣1+5^(e 5) ∧ r^4%25≠1 ∧ ¬5∣(1+5^(e 5)).factorization r) →
    (∃ r∈F, r≠2 ∧ (r%5=2 ∨ r%5=3) ∧ Odd ((1+5^(e 5)).factorization r) ∧
      (r-1).factorization 2=(e 5).factorization 2+1 ∧
      ((e 5).factorization 2 ≤ a.factorization 2 → ¬r∣2^a+1 ∧
        (Even (e r) → ∃ p∈F, p≠2 ∧ p≠5 ∧ p≠r ∧ Odd ((1+p^(e p)).factorization r)))) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1.H2 := by
  rintro ⟨A,absent⟩ ⟨B,present⟩
  refine ⟨max A B,?_⟩
  intro n up S spec _ n3 eight large simple even parity sources order seed
    f3 f4 f5 f6 f3out f4out f5out five seven incoming
  have height : 8≤n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two]; omega
  have witness := seed
  obtain ⟨z,zs,_,zbig,_⟩ := witness
  have many := at_least_five up spec height seven n3 simple five zs zbig
  obtain ⟨lifted,level⟩ := outward_data up spec five large eight
  by_cases hasSeven : 7∈S
  · have margin (z : ℕ) (hz : z∈S) (big : 257≤z) :
        (1/29:ℚ) < ∑ p∈(S\{5,7}).erase z, 1/(p:ℚ) := by
      apply finite_screen (d:=29) up spec height seven simple
        (insert_subset five (singleton_subset_iff.mpr hasSeven)) hz (by simp; omega) big
      exact Or.inl ⟨rfl,7,by decide,rfl⟩
    exact (present n up S spec many n3 eight large simple even parity sources order seed
      f3 f4 f5 f6 f3out f4out f5out five seven incoming hasSeven margin lifted level).trans
      (le_max_right ..)
  · have missing : ¬7∣n := by
      intro h
      have prime : Nat.Prime 7 := by decide
      have pos := prime.factorization_pos_of_dvd up.2.ne' h
      exact hasSeven ((spec 7).mpr ⟨prime,by decide,(prime.pow_dvd_iff_le_factorization up.2.ne').mpr (by omega)⟩)
    exact (absent n up S spec many n3 eight large simple even parity sources order seed
      f3 f4 f5 f6 f3out f4out f5out five seven incoming missing
      (fun z hz big => mass_off_five up spec height seven simple five hz big) lifted level).trans
      (le_max_left ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H2_R2
