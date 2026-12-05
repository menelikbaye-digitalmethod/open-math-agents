import OMAStatements.S_oeis_a303769

/-!
# Karttunen's bit walk and squarefree divisor walk

We reduce agreement of the two literal greedy walks to two properties of the
additive walk's visited bit sets. At a deletion, at most one smaller set bit
remains available for a competing deletion. At an insertion every submask
has already occurred. These properties follow in the written proof from the
ternary block formula and a finite-state certificate. Here the comparison
of the actual two histories is proved for all n, including arbitrary compound
divisors and the minimum over primes in the upward rule.
-/

namespace OMA.R_oeis_a303769_R1
open OMA.S_oeis_a303769 Finset

def H1 : Prop := ∀ n i, i∈(a303769 n).bitIndices.toFinset → (a303769 (n+1)).bitIndices.toFinset = ((a303769 n).bitIndices.toFinset).erase i →
  ∀ j∈(a303769 n).bitIndices.toFinset, ∀ k∈(a303769 n).bitIndices.toFinset, j < i → k < i → j=k

def H2 : Prop := ∀ n, (a303769 n).bitIndices.toFinset ⊆ (a303769 (n+1)).bitIndices.toFinset →
  ∀ U ⊆ (a303769 n).bitIndices.toFinset, ∃ j≤n, (a303769 j).bitIndices.toFinset=U

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a303769.main := by
  intro h₁ h₂
  classical
  let sqval (S : Finset ℕ) : ℕ := ∏ i ∈ S, Nat.nth Nat.Prime i
  let mask (S : Finset ℕ) : ℕ := ∑ i ∈ S, 2^i
  have p_injective : Function.Injective (Nat.nth Nat.Prime) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  have positive (S : Finset ℕ) : 0<sqval S := Finset.prod_pos (fun i _ => (Nat.prime_nth_prime i).pos)

  have a048675_sqval (S : Finset ℕ) : a048675 (sqval S) = mask S := by
    classical
    induction S using Finset.induction_on with
    | empty => simp [sqval,mask,a048675]
    | insert i S hi ih =>
      have e : sqval (insert i S) = Nat.nth Nat.Prime i * sqval S := by simp [sqval,hi]
      rw [e]
      change a048675 _ = ∑ u ∈ insert i S, 2^u
      rw [Finset.sum_insert hi,←show mask S = ∑ i ∈ S, 2^i from rfl,← ih]
      simp only [a048675, Nat.factorization_mul (Nat.prime_nth_prime i).ne_zero (positive S).ne',
        Finsupp.sum_add_index' (h := fun p e : ℕ => e*2^Nat.primeCounting' p)
          (fun _ => zero_mul _) (fun _ _ _ => add_mul ..),
        (Nat.prime_nth_prime i).factorization,Finsupp.sum_single_index (h := fun p e : ℕ => e*2^Nat.primeCounting' p) (zero_mul _),
        one_mul,Nat.primeCounting'_nth_eq]

  have factor_set (S : Finset ℕ) : (sqval S).primeFactors = S.image (Nat.nth Nat.Prime) := by
    rw [show sqval S = ∏ p ∈ S.image (Nat.nth Nat.Prime), p by
      rw [Finset.prod_image p_injective.injOn]]
    apply Nat.primeFactors_prod
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact Nat.prime_nth_prime i

  have squarefree (S : Finset ℕ) : Squarefree (sqval S) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i _ j _ hij
      exact Nat.coprime_iff_isRelPrime.mp (((Nat.prime_nth_prime i).coprime_iff_not_dvd).mpr (fun h =>
        hij (p_injective (((Nat.prime_dvd_prime_iff_eq (Nat.prime_nth_prime i) (Nat.prime_nth_prime j)).mp h)))))
    · intro i _; exact (Nat.prime_nth_prime i).squarefree

  have divisor_iff {d : ℕ} (S : Finset ℕ) : d ∣ sqval S ↔ ∃ U ⊆ S, d = sqval U := by
    classical
    constructor
    · intro hd
      let U := d.primeFactors.image Nat.primeCounting'
      have hset := Nat.primeFactors_mono hd (positive S).ne'
      rw [factor_set] at hset
      have inv (p) (hp : p∈d.primeFactors) : Nat.nth Nat.Prime (Nat.primeCounting' p) = p :=
        Nat.nth_count (Nat.mem_primeFactors.mp hp).1
      refine ⟨U,?_,?_⟩
      · intro i hi
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
        obtain ⟨j,hj,rfl⟩ := mem_image.mp (hset hp)
        simpa using hj
      · unfold sqval U
        rw [Finset.prod_image (show Set.InjOn Nat.primeCounting' (↑d.primeFactors) by
          intro x hx y hy h; rw [← inv x hx,← inv y hy,h])]
        simpa only [Finset.prod_congr rfl inv] using (Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd hd (squarefree S))).symm
    · rintro ⟨U,hU,rfl⟩; exact Finset.prod_dvd_prod_of_subset U S _ hU


  have sqval_mono {S T : Finset ℕ} (h : S⊆T) : sqval S ≤ sqval T :=
    Nat.le_of_dvd (positive T) (Finset.prod_dvd_prod_of_subset _ _ _ h)
  have sqval_inj : Function.Injective sqval := by
    intro S T e
    have h := congrArg Nat.primeFactors e
    simpa only [factor_set,Finset.image_injective p_injective |>.eq_iff] using h

  have larger_divisor_deletes_one {S U : Finset ℕ} {i : ℕ} (hi : i∈S)
      (sub : U ⊆ S) (ne : U ≠ S)
      (large : sqval (S.erase i) < sqval U)
      (uniqueLow : ∀ j ∈ S, ∀ k ∈ S, j < i → k < i → j = k) :
      ∃ j ∈ S, j < i ∧ U = S.erase j := by
    classical
    have complement : sqval (S\U)*sqval U = sqval S := Finset.prod_sdiff sub
    have single : Nat.nth Nat.Prime i * sqval (S.erase i) = sqval S := by
      symm; exact (Finset.mul_prod_erase S (Nat.nth Nat.Prime) hi).symm
    have small : sqval (S\U) < Nat.nth Nat.Prime i := by
      by_contra! h
      have h' := Nat.mul_le_mul_right (sqval U) h
      have h'' := Nat.mul_lt_mul_of_pos_left large (Nat.prime_nth_prime i).pos
      omega
    have low (j) (hj : j∈S\U) : j < i := by
      have H : {j} ⊆ S\U := Finset.singleton_subset_iff.mpr hj
      have LE := sqval_mono H
      simp [sqval] at LE
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp (lt_of_le_of_lt LE small)
    obtain ⟨j,hj⟩ : (S\U).Nonempty := by
      rw [Finset.sdiff_nonempty]; intro rev; exact ne (Finset.Subset.antisymm sub rev)
    have jm := (Finset.mem_sdiff.mp hj).1
    refine ⟨j,jm,low j hj,?_⟩
    ext u
    rw [Finset.mem_erase]
    constructor
    · intro hu; exact ⟨fun eq => (Finset.mem_sdiff.mp hj).2 (eq ▸ hu),sub hu⟩
    · rintro ⟨neq,hu⟩
      by_contra miss
      have inDiff := Finset.mem_sdiff.mpr ⟨hu,miss⟩
      exact neq (uniqueLow u hu j jm (low u inDiff) (low j hj))
  let bits (x : ℕ) : Finset ℕ := x.bitIndices.toFinset
  have mask_bits (x : ℕ) : mask (bits x) = x := by
    simpa only [mask,bits,List.sum_toFinset _ Nat.bitIndices_nodup,Nat.sum_map_two_pow_bitIndices]
  have bits_mask (S : Finset ℕ) : bits (mask S) = S := by
    let l := S.sort (· ≤ ·)
    have hl : l.SortedLT := (S.sortedLT_sort)
    have he : l.toFinset = S := by simp [l]
    have hz : mask S = (l.map (fun i => 2^i)).sum := by
      rw [← List.sum_toFinset _ hl.pairwise.nodup,he]
    rw [hz]; exact congrArg List.toFinset (Nat.bitIndices_sum_map_two_pow hl) |>.trans he
  have mask_inj : Function.Injective mask := fun a b e => by simpa only [bits_mask] using congrArg bits e
  have test_mask (S : Finset ℕ) (i : ℕ) : (mask S).testBit i = true ↔ i∈S := by
    have e : i ∈ bits (mask S) ↔ i∈S := by rw [bits_mask]
    simpa only [bits,List.mem_toFinset,Nat.mem_bitIndices] using e
  have mask_erase {i : ℕ} {S : Finset ℕ} (hi : i ∈ S) :
      mask (S.erase i) = mask S - 2^i := by
    have h := Finset.sum_erase_add S (fun j => 2^j) hi
    unfold mask
    omega
  have mask_insert {i : ℕ} {S : Finset ℕ} (hi : i ∉ S) :
      mask (insert i S) = mask S + 2^i := by simp [mask,hi,add_comm]
  have index_bound {S : Finset ℕ} {i : ℕ} (hi : i∈S) : i ≤ mask S := by
    exact Nat.lt_two_pow_self.le.trans (Nat.ge_two_pow_of_testBit ((test_mask S i).mpr hi))

  have histA_mem (n : ℕ) (y : ℕ) : y∈histA n ↔ ∃ j≤n, a303769 j=y := by
    induction n with
    | zero => simp [histA,a303769,eq_comm]
    | succ n ih =>
      change y∈stepA (histA n)::histA n ↔ _
      have e : a303769 (n+1)=stepA (histA n) := rfl
      rw [List.mem_cons,ih,←e]
      constructor
      · rintro (rfl|⟨j,hj,rfl⟩)
        · exact ⟨n+1,le_rfl,rfl⟩
        · exact ⟨j,by omega,rfl⟩
      · rintro ⟨j,hj,rfl⟩
        by_cases h : j=n+1
        · simp [h]
        · exact Or.inr ⟨j,by omega,rfl⟩

  let Down (S : Finset ℕ) (l : List ℕ) : Finset ℕ :=
    (S.image (fun i => mask (S.erase i))).filter (fun y => y∉l)
  have stepA_formula (l : List ℕ) {S : Finset ℕ} (he : l.headD 0=mask S) :
      stepA l = if h : (Down S l).Nonempty then (Down S l).max' h else
        sInf {y | ∃ j : ℕ, j∉S ∧ y=mask (insert j S) ∧ y∉l} := by
    classical
    have inds : ((range (mask S+1)).filter (fun j => (mask S).testBit j=true))=S := by
      ext i; simp only [mem_filter,mem_range,test_mask,and_iff_right_iff_imp]
      exact fun h => Nat.lt_succ_of_le (index_bound h)
    have imageEq : (S.image (fun j => mask S-2^j)) = S.image (fun j => mask (S.erase j)) :=
      Finset.image_congr (fun j hj => (mask_erase hj).symm)
    have setEq : {y | ∃ j : ℕ, (mask S).testBit j=false ∧ y=mask S+2^j ∧ y∉l} =
        {y | ∃ j : ℕ, j∉S ∧ y=mask (insert j S) ∧ y∉l} := by
      ext y
      constructor
      · rintro ⟨j,hj,hy,hl⟩
        have nj : j∉S := fun H => by simpa [hj] using (test_mask S j).mpr H
        exact ⟨j,nj,by simpa [mask_insert nj] using hy,hl⟩
      · rintro ⟨j,hj,hy,hl⟩
        exact ⟨j,by simpa [Bool.eq_false_iff,test_mask] using hj,by simpa [mask_insert hj] using hy,hl⟩
    unfold stepA
    simp only [he,inds,imageEq,setEq,Down]

  /- There is always a fresh bit to add above all masks in a finite history. -/
  have fresh_insert (S : Finset ℕ) (l : List ℕ) :
      ∃ j, j∉S ∧ mask (insert j S)∉l := by
    let j := l.sum+mask S+1
    have big : mask S < j := by dsimp [j];omega
    have hj : j∉S := fun h => big.not_ge (index_bound h)
    refine ⟨j,hj,?_⟩
    intro h
    have bound := List.single_le_sum (fun u (_ : u∈l) => Nat.zero_le u) _ h
    rw [mask_insert hj] at bound
    have := Nat.lt_two_pow_self (n:=j)
    dsimp [j] at *
    omega


  have lift_step (l v : List ℕ) (S T : Finset ℕ)
      (aHead : l.headD 0 = mask S) (bHead : v.headD 1 = sqval S)
      (seen : ∀ U, sqval U ∈ v ↔ mask U ∈ l) (current : mask S ∈ l)
      (actual : mask T = stepA l)
      (downGeom : ∀ i ∈ S, T = S.erase i → ∀ j∈S, ∀ k∈S, j < i → k < i → j=k)
      (upGeom : S ⊆ T → ∀ U ⊆ S, mask U ∈ l) : stepB v = sqval T := by
    classical
    rw [stepA_formula l aHead] at actual
    let ds := (sqval S).divisors.filter (fun d => d∉v)
    have dsE (d) : d∈ds ↔ d∣sqval S ∧ d∉v := by simp [ds,Nat.mem_divisors,(positive S).ne']
    change (if h : ((v.headD 1).divisors.filter (fun d => d∉v)).Nonempty then _ else _) = _
    simp only [bHead]
    by_cases hd : (Down S l).Nonempty
    · rw [dif_pos hd] at actual
      have mem := (Down S l).max'_mem hd
      rw [←actual] at mem
      obtain ⟨hh,fresh⟩ := Finset.mem_filter.mp mem
      obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hh
      have te : T = S.erase i := (mask_inj eq).symm
      have sub : T⊆S := te ▸ Finset.erase_subset ..
      have dT : sqval T ∈ ds := (dsE _).mpr ⟨(divisor_iff S).mpr ⟨T,sub,rfl⟩, fun h => fresh ((seen T).mp h)⟩
      rw [dif_pos (show ds.Nonempty from ⟨_,dT⟩)]
      apply le_antisymm _ (Finset.le_max' ds _ dT)
      have hm := (dsE _).mp (ds.max'_mem ⟨_,dT⟩)
      obtain ⟨U,hU,eU⟩ := (divisor_iff S).mp hm.1
      rw [eU]
      by_contra! exceeds
      have unseen : mask U ∉ l := fun h => hm.2 (eU ▸ (seen U).mpr h)
      have ne : U ≠ S := fun e => unseen (e ▸ current)
      rw [te] at exceeds
      obtain ⟨j,hj,ji,ej⟩ := larger_divisor_deletes_one hi hU ne exceeds (downGeom i hi te)
      have memU : mask U ∈ Down S l := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,hj,congrArg mask ej.symm⟩,unseen⟩
      have less := Finset.le_max' _ _ memU
      rw [← actual,te,ej,mask_erase hj,mask_erase hi] at less
      have hbi := Nat.ge_two_pow_of_testBit ((test_mask S i).mpr hi)
      have powlt : (2:ℕ)^j < 2^i := Nat.pow_lt_pow_right (by decide) ji
      omega
    · rw [dif_neg hd] at actual
      let candidates : Set ℕ := {y | ∃ j : ℕ, j∉S ∧ y=mask (insert j S) ∧ y∉l}
      obtain ⟨u,hu,ff⟩ := fresh_insert S l
      have cne : candidates.Nonempty := ⟨_,u,hu,rfl,ff⟩
      have hmin := Nat.sInf_mem cne
      change mask T = sInf candidates at actual
      rw [←actual] at hmin
      obtain ⟨j,hj,hT,ffT⟩ := hmin
      have te : T=insert j S := mask_inj hT
      have sub : S⊆T := te ▸ Finset.subset_insert ..
      have empty : ¬ds.Nonempty := by
        rintro ⟨d,hd'⟩
        obtain ⟨dvd,miss⟩ := (dsE d).mp hd'
        obtain ⟨U,hU,rfl⟩ := (divisor_iff S).mp dvd
        exact miss ((seen U).mpr (upGeom sub U hU))
      rw [dif_neg empty,te]
      have einsert {u} (h : u∉S) : sqval (insert u S) = sqval S * Nat.nth Nat.Prime u := by
        simp [sqval,h,mul_comm]
      have pdiv (p) (pp:p.Prime) : p∣sqval S ↔ p∈S.image (Nat.nth Nat.Prime) := by
        rw [← factor_set,Nat.mem_primeFactors_of_ne_zero (positive S).ne',and_iff_right pp]
      let ps : Set ℕ := {p | p.Prime ∧ ¬ p∣sqval S ∧ sqval S*p∉v}
      have pgood : Nat.nth Nat.Prime j ∈ ps := by
        refine ⟨Nat.prime_nth_prime j,?_,?_⟩
        · intro dv
          obtain ⟨i,hi,e⟩ := Finset.mem_image.mp ((pdiv _ (Nat.prime_nth_prime j)).mp dv)
          exact hj (p_injective e ▸ hi)
        · rw [← einsert hj]
          intro present; exact ffT (hT ▸ (seen _).mp present)
      have pmin := Nat.sInf_mem (show ps.Nonempty from ⟨_,pgood⟩)
      have prime : (sInf ps).Prime := pmin.1
      let z := Nat.primeCounting' (sInf ps)
      have pz : Nat.nth Nat.Prime z = sInf ps := Nat.nth_count prime
      have hz : z∉S := fun h => pmin.2.1 ((pdiv _ prime).mpr (Finset.mem_image.mpr ⟨z,h,pz⟩))
      have missing : mask (insert z S) ∉ l := by
        intro h; have fail := (seen _).mpr h
        rw [einsert hz,pz] at fail; exact pmin.2.2 fail
      have upper := Nat.sInf_le (s:=candidates) (m:=mask (insert z S)) ⟨z,hz,rfl,missing⟩
      rw [←actual,hT,mask_insert hj,mask_insert hz] at upper
      have jz : j≤z := by
        by_contra! ht
        have hp : (2:ℕ)^z < 2^j := Nat.pow_lt_pow_right (by decide) ht
        omega
      have qeq := le_antisymm (Nat.sInf_le pgood) (pz ▸ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone jz)
      rw [einsert hj]; exact congrArg (sqval S * ·) qeq


  have histB_mem (n : ℕ) (y : ℕ) : y∈histB n ↔ ∃ j≤n, a303762 j=y := by
    induction n with
    | zero => simp [histB,a303762,eq_comm]
    | succ n ih =>
      change y∈stepB (histB n)::histB n ↔ _
      rw [List.mem_cons,ih,←show a303762 (n+1)=stepB (histB n) from rfl]
      constructor
      · rintro (rfl|⟨j,hj,rfl⟩)
        · exact ⟨n+1,le_rfl,rfl⟩
        · exact ⟨j,by omega,rfl⟩
      · rintro ⟨j,hj,rfl⟩
        by_cases h : j=n+1
        · simp [h]
        · exact Or.inr ⟨j,by omega,rfl⟩

  let state (n : ℕ) := bits (a303769 n)
  have mask_state (n : ℕ) : mask (state n) = a303769 n := mask_bits _

  have val (n) : a303762 n = sqval (state n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simp [a303762,histB,state,a303769,histA,bits,sqval]
      | succ n =>
        have prev := ih n (by omega)
        apply lift_step (histA n) (histB n) (state n) (state (n+1))
        · exact (mask_state n).symm
        · exact prev
        · intro U
          rw [histB_mem,histA_mem]
          constructor
          · rintro ⟨j,hj,eq⟩
            rw [ih j (by omega)] at eq
            exact ⟨j,hj,(mask_state j).symm.trans (congrArg mask (sqval_inj eq))⟩
          · rintro ⟨j,hj,eq⟩
            have e := (mask_state j).trans eq
            exact ⟨j,hj,(ih j (by omega)).trans (congrArg sqval (mask_inj e))⟩
        · exact (histA_mem ..).mpr ⟨n,le_rfl,(mask_state n).symm⟩
        · exact mask_state (n+1)
        · exact h₁ n
        · intro sub U hU
          obtain ⟨j,hj,rfl⟩ := h₂ n sub U hU
          exact (histA_mem ..).mpr ⟨j,hj,(mask_state j).symm⟩
  intro n
  rw [val, a048675_sqval, mask_state]
end OMA.R_oeis_a303769_R1
