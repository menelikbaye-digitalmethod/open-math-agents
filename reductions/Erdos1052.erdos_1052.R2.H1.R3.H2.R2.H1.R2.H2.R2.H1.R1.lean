import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R2_H2_R2

-- Even shifts charge distinct simple prime targets to the 3-adic budget.
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R2_H2_R2_H1_R1

open scoped Classical

private theorem simpleProd {n : ℕ} (bal : (∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n)
    {s : Finset ℕ} (hs : ∀ p ∈ s, p ∈ n.primeFactors ∧ n.factorization p=1) :
    (∏ p ∈ s,(p+1)) ∣ 2*n := by
  rw [← bal]
  have he : (∏ p ∈ s,(p+1)) = ∏ p ∈ s,(1+p^n.factorization p) := by
    apply Finset.prod_congr rfl; intro p hp; rw [(hs p hp).2]; simp [add_comm]
  rw [he]; exact Finset.prod_dvd_prod_of_subset _ _ _ (fun p hp => (hs p hp).1)

private theorem inj {n : ℕ} (hn : n≠0) (bal : (∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n)
    (Q : Finset ℕ) (t : ℕ → ℕ) (hs : ∀ q ∈ Q, q ∈ n.primeFactors ∧ n.factorization q=1)
    (ht : ∀ q ∈ Q, (t q).Prime ∧ t q ≠ 2 ∧ n.factorization (t q)=1 ∧ t q ∣ q+1) : Set.InjOn t Q := by
  intro i hi j hj hij
  by_contra hne
  have hdm : (i+1)*(j+1) ∣ 2*n := by
    have hp := simpleProd bal (s:={i,j}) (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl|rfl; exact hs _ hi; exact hs _ hj)
    simpa [hne] using hp
  obtain ⟨pr,h2,hval,hdi⟩ := ht i hi
  have hdj := (ht j hj).2.2.2
  rw [← hij] at hdj
  have hpow : (t i)^2 ∣ 2*n := by simpa [pow_two] using (mul_dvd_mul hdi hdj).trans hdm
  have hc : (t i).Coprime 2 := pr.coprime_iff_not_dvd.mpr (by intro h; rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp h with h|h <;> grind [Nat.Prime.ne_one])
  have hyp := (pr.pow_dvd_iff_le_factorization hn).mp ((hc.pow_left 2).dvd_of_dvd_mul_left hpow)
  omega

private theorem targets {q t k : ℕ} (hq : q.Prime) (hbig : 3<q) (hk : Even k) (he : q+1=2^k*t) (ht : t=1 ∨ t.Prime) : t.Prime ∧ (t=3 ∨ 3 ∣ t+1) := by
  obtain ⟨u,hu⟩ := hk
  have powm : 2^k ≡ 1 [MOD 3] := by
    rw [show k=2*u by omega,pow_mul]; simpa using (show 2^2 ≡ 1 [MOD 3] by decide).pow u
  have hm : q+1 ≡ t [MOD 3] := by rw [he]; simpa using powm.mul_right t
  change (q+1)%3=t%3 at hm
  have hq3 : ¬3 ∣ q := fun hd => (Nat.dvd_prime hq).mp hd |>.elim (by omega) (by omega)
  have tp : t.Prime := ht.resolve_left (by intro h; subst t; omega)
  refine ⟨tp,?_⟩
  by_cases dv : 3 ∣ t
  · exact Or.inl (((Nat.dvd_prime tp).mp dv).resolve_left (by decide)).symm
  · exact Or.inr (by omega)

private theorem count (n : ℕ) (hn : n≠0) (bal : (∏ p ∈ n.primeFactors, (1+p^n.factorization p))=2*n)
    (Q : Finset ℕ) (t k : ℕ → ℕ)
    (hs : ∀ q ∈ Q, q ∈ n.primeFactors ∧ n.factorization q=1 ∧ 3<q ∧ Even (k q) ∧ q+1=2^(k q)*t q)
    (ht : ∀ q ∈ Q, t q=1 ∨ (t q ∈ n.primeFactors ∧ t q≠2 ∧ n.factorization (t q)=1)) :
    Q.card ≤ n.factorization 3 + (if n.factorization 3=1 then 1 else 0) := by
  classical
  let W := (Q.image t).erase 3
  have tgt (q) (hq : q∈Q) : t q ∈ n.primeFactors ∧ t q≠2 ∧ n.factorization (t q)=1 ∧ (t q=3 ∨ 3∣t q+1) := by
    obtain ⟨m,hv,hh,hev,he⟩ := hs q hq
    have h := targets (Nat.mem_primeFactors.mp m).1 hh hev he ((ht q hq).imp_right (fun x => (Nat.mem_primeFactors.mp x.1).1))
    obtain ⟨mt,nt,vt⟩ := (ht q hq).resolve_left h.1.ne_one
    exact ⟨mt,nt,vt,h.2⟩
  have hI := inj hn bal Q t (fun q hq => ⟨(hs q hq).1,(hs q hq).2.1⟩) (by
    intro q hq; obtain ⟨m,h2,hv,_⟩ := tgt q hq
    exact ⟨(Nat.mem_primeFactors.mp m).1,h2,hv,(hs q hq).2.2.2.2 ▸ dvd_mul_left _ _⟩)
  have hW (p) (hp : p∈W) : p ∈ n.primeFactors ∧ n.factorization p=1 ∧ 3 ∣ p+1 := by
    obtain ⟨h3,hm⟩ := Finset.mem_erase.mp hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨m,_,v,cond⟩ := tgt q hq
    exact ⟨m,v,cond.resolve_left h3⟩
  have Hpow : 3^W.card ∣ 2*n := by
    have hp := Finset.prod_dvd_prod_of_dvd (s:=W) (fun _ => 3) (fun p => p+1) (fun p hp => (hW p hp).2.2)
    exact (by simpa using hp : 3^W.card ∣ ∏ p ∈ W,(p+1)).trans (simpleProd bal (fun p hp => ⟨(hW p hp).1,(hW p hp).2.1⟩))
  have hcount := ((show Nat.Prime 3 by decide).pow_dvd_iff_le_factorization hn).mp (((show Nat.Coprime 3 2 by decide).pow_left W.card).dvd_of_dvd_mul_left Hpow)
  have hh := Finset.card_image_of_injOn hI
  by_cases hm : 3 ∈ Q.image t
  · obtain ⟨q,hq,heq⟩ := Finset.mem_image.mp hm
    have hz := (tgt q hq).2.2.1; rw [heq] at hz
    have hc : W.card = (Q.image t).card-1 := Finset.card_erase_of_mem hm
    simp [hz]; omega
  · have hc : W = Q.image t := Finset.erase_eq_of_notMem hm
    rw [hc,hh] at hcount; omega

def H1 : Prop := ∀ c : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ r ∈ U, r ^ n.factorization r) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (∀ r ∈ R \ U, A < r ^ n.factorization r) →
      let F := P.filter (fun q => 4 ∣ q+1 ∧ (ordCompl[2] (q+1) = 1 ∨ ordCompl[2] (q+1) ∈ P))
      (F.filter (fun q => 32 ∣ q+1 ∧ ¬ Even ((q+1).factorization 2))).card ≤ A

def H2 : Prop := ∀ c : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ r ∈ U, r ^ n.factorization r) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (∀ r ∈ R \ U, A < r ^ n.factorization r) →
      let F := P.filter (fun q => 4 ∣ q+1 ∧ (ordCompl[2] (q+1) = 1 ∨ ordCompl[2] (q+1) ∈ P))
      3 ∈ R \ U → (F.filter (fun q => 32 ∣ q+1 ∧ Even ((q+1).factorization 2))).card ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R2_H2_R2.H1 := by
  classical
  intro h1 h2 c
  obtain ⟨A,hA⟩ := h1 c
  obtain ⟨B,hB⟩ := h2 c
  refine ⟨A + B + c + 2, ?_⟩
  intro n hn
  dsimp only
  intro hcard U hU hc hsort hne hbig
  let P := n.primeFactors.filter (fun q => q≠2 ∧ n.factorization q=1)
  let R := n.primeFactors.filter (fun r => r≠2 ∧ n.factorization r≠1)
  let F := P.filter (fun q => 4 ∣ q+1 ∧ (ordCompl[2] (q+1)=1 ∨ ordCompl[2] (q+1)∈P))
  let D := F.filter (fun q => 32 ∣ q+1)
  let Q := F.filter (fun q => 32 ∣ q+1 ∧ Even ((q+1).factorization 2))
  let O := F.filter (fun q => 32 ∣ q+1 ∧ ¬Even ((q+1).factorization 2))
  have oddbound : O.card ≤ A := hA n hn hcard U hU hc hsort hne (fun r hr => by have := hbig r hr; omega)
  have evenbound : Q.card ≤ B+c+2 := by
    by_cases h3 : 3 ∈ R \ U
    · have hh : Q.card ≤ B := hB n hn hcard U hU hc hsort hne (fun r hr => by have := hbig r hr; omega) h3
      omega
    have units (q) (hq : q∈Q) : q∈n.primeFactors ∧ n.factorization q=1 ∧ 3<q ∧ Even ((q+1).factorization 2) ∧ q+1=2^((q+1).factorization 2)*ordCompl[2] (q+1) := by
      obtain ⟨hm,hd,hev⟩ := Finset.mem_filter.mp hq
      obtain ⟨hp,_⟩ := Finset.mem_filter.mp hm
      obtain ⟨hh,_,hv⟩ := Finset.mem_filter.mp hp
      have lo := Nat.le_of_dvd (by omega : 0<q+1) hd
      exact ⟨hh,hv,by omega,hev,(Nat.ordProj_mul_ordCompl_eq_self _ _).symm⟩
    have parts (q) (hq : q∈Q) : ordCompl[2] (q+1)=1 ∨ (ordCompl[2] (q+1)∈n.primeFactors ∧ ordCompl[2] (q+1)≠2 ∧ n.factorization (ordCompl[2] (q+1))=1) := by
      have hm : q∈F := (Finset.mem_filter.mp hq).1
      exact (Finset.mem_filter.mp hm).2.2.imp_right (fun ht => Finset.mem_filter.mp ht)
    have balance := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne').symm.trans
      (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
    have cb := count n hn.2.ne' balance Q (fun q => ordCompl[2] (q+1)) (fun q => (q+1).factorization 2) units parts
    by_cases v : n.factorization 3 ≤ 1
    · split at cb <;> omega
    have p3 : 3 ∈ R := by
      apply Finset.mem_filter.mpr
      have pd := ((by decide : Nat.Prime 3).dvd_iff_one_le_factorization hn.2.ne').mpr (by omega)
      exact ⟨Nat.mem_primeFactors.mpr ⟨(by decide),pd,hn.2.ne'⟩,by decide,by omega⟩
    have hu3 : 3∈U := by by_contra hh; exact h3 (Finset.mem_sdiff.mpr ⟨p3,hh⟩)
    have dvdC : 3^(n.factorization 3) ∣ c := hc ▸ Finset.dvd_prod_of_mem (fun r => r^(n.factorization r)) hu3
    have cpos : 0<c := by rw [← hc]; apply Finset.prod_pos; intro r hr; have hm := (Finset.mem_filter.mp (hU hr)).1; exact pow_pos (Nat.mem_primeFactors.mp hm).1.pos _
    have vl := Nat.le_of_dvd cpos dvdC
    have vv : n.factorization 3 < 3^(n.factorization 3) := Nat.lt_pow_self (by decide)
    split at cb <;> omega
  have he := Finset.card_filter_add_card_filter_not (s:=D) (fun q => Even ((q+1).factorization 2))
  have heq : D.filter (fun q => Even ((q+1).factorization 2)) = Q := by ext q; simp [D,Q,and_assoc]
  have hoq : D.filter (fun q => ¬Even ((q+1).factorization 2)) = O := by ext q; simp [D,O,and_assoc]
  rw [heq,hoq] at he
  change D.card ≤ _; omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R2_H2_R2_H1_R1
