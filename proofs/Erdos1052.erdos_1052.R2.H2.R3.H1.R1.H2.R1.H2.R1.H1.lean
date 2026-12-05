import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R1.H2.R1
-- Credit: @ChristFollower873461
-- H1 := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →     ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,       let b := 2 ^ a * c       let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)       5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →       (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →       u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →       let d := fun p : ℕ => (S.filter (fun r => r ∣ 1+p)).card       (S.filter (fun p => 3 ≤ cardFactors (ordCompl[2] (1+p)) ∧ d p = 2)).card ≤ K  -- Count vertices with three distinct simple children, without weighting by degree.

open ArithmeticFunction
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1

private lemma prime_product_squarefree (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simpa using squarefree_one
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have xp := hp x (Finset.mem_insert_self x s)
    have sp : ∀ p ∈ s, p.Prime := fun p h => hp p (Finset.mem_insert_of_mem h)
    have hcop : x.Coprime (∏ p ∈ s, p) := Nat.coprime_prod_right_iff.mpr fun p h =>
      xp.coprime_iff_not_dvd.mpr fun hd => hx (((sp p h).dvd_iff_eq xp.ne_one).mp hd ▸ h)
    exact (Nat.squarefree_mul hcop).mpr ⟨xp.squarefree, ih sp⟩

private lemma factors_prod (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) :
    cardFactors (∏ p ∈ S, p) = S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have xp := hp x (Finset.mem_insert_self x s)
    have sp : ∀ p ∈ s, p.Prime := fun p h => hp p (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hx, cardFactors_mul xp.ne_zero
      (Finset.prod_ne_zero_iff.mpr fun p h => (sp p h).ne_zero),
      cardFactors_apply_prime xp, ih sp, Finset.card_insert_of_notMem hx, Nat.add_comm]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro c hc _
  refine ⟨c, ?_⟩
  intro a S
  dsimp only
  intro ha _ _ hp bal
  let f (p : ℕ) := ordCompl[2] (1+p)
  let T := S.filter (fun p => 3 ≤ cardFactors (f p) ∧ (S.filter (fun r => r ∣ 1+p)).card = 2)
  change T.card ≤ c
  have st : T ⊆ S := Finset.filter_subset _ _
  have spr : ∀ p ∈ S, p.Prime := fun p h => (hp p h).1
  have sn : ∀ p ∈ S, p ≠ 2 := fun p h he => (hp p h).2 (he ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) c)
  have flat := odd_balance_eq (by omega : 0 < a) hc (fun p h => ⟨spr p h,sn p h⟩) bal
  have divall : (∏ p ∈ S, f p) ∣ c * (∏ p ∈ S, p) := by
    rw [← flat]; exact dvd_mul_left _ _
  let g (p : ℕ) := (f p).gcd c
  have cp : c.Coprime (∏ p ∈ S, p) := Nat.coprime_prod_right_iff.mpr fun p h =>
    ((spr p h).coprime_iff_not_dvd.mpr (fun hd => (hp p h).2 (dvd_mul_of_dvd_right hd _))).symm
  have big (p : ℕ) (h : p ∈ T) : 2 ≤ g p := by
    have hpos : 0 < g p := Nat.gcd_pos_of_pos_right _ hc.pos
    by_contra! small
    have cop : (f p).Coprime c := by change g p = 1; omega
    have hd := cop.dvd_of_dvd_mul_left ((Finset.dvd_prod_of_mem f (st h)).trans divall)
    have sqf := (prime_product_squarefree S spr).squarefree_of_dvd hd
    have hcard : cardFactors (f p) = (f p).primeFactors.card := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree sqf]
      exact factors_prod _ (fun q hq => Nat.prime_of_mem_primeFactors hq)
    have sub : (f p).primeFactors ⊆ S.filter (fun r => r ∣ 1+p) := by
      intro r hr
      have rp := Nat.prime_of_mem_primeFactors hr
      have rd := Nat.dvd_of_mem_primeFactors hr
      obtain ⟨q,hq,hdiv⟩ := (rp.prime.dvd_finsetProd_iff _).mp (rd.trans hd)
      have eqv := (Nat.prime_dvd_prime_iff_eq rp (spr q hq)).mp hdiv
      exact Finset.mem_filter.mpr ⟨eqv ▸ hq, rd.trans (Nat.ordCompl_dvd (1+p) 2)⟩
    obtain ⟨high, two⟩ := (Finset.mem_filter.mp h).2
    have hle := Finset.card_le_card sub
    omega
  have gd : (∏ p ∈ T, g p) ∣ c * (∏ p ∈ S, p) :=
    ((Finset.prod_dvd_prod_of_dvd _ _ fun p _ => Nat.gcd_dvd_left (f p) c).trans
      (Finset.prod_dvd_prod_of_subset _ _ f st)).trans divall
  have gc : (∏ p ∈ T, g p).Coprime (∏ p ∈ S, p) :=
    Nat.coprime_prod_left_iff.mpr fun p _ => cp.coprime_dvd_left (Nat.gcd_dvd_right (f p) c)
  have bd := Nat.le_of_dvd hc.pos (gc.dvd_of_dvd_mul_right gd)
  have lower : 2^T.card ≤ ∏ p ∈ T, g p := by
    simpa using (Finset.prod_le_prod' (f := fun _ : ℕ => 2) (g := g) big)
  have exp : T.card < 2 ^ T.card := Nat.lt_two_pow_self
  omega

