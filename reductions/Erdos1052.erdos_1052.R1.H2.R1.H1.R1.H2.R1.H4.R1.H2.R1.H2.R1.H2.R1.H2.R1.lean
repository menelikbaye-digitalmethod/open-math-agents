import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @natepol88-stack

/-!
To bound shortest paths from terminals, it suffices to check the primes supplied
by the two exceptional prime powers and the primes that share a simple supplier.
Indeed a largest counterexample has a larger supplier unless it divides a seed.
A bounded path to this supplier has a last edge. Its penultimate vertex either
gives the required path by truncation or exhibits a second large prime divisor
of the same successor.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem seed_or_supplier {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11)
    (hq : q ∈ n.primeFactors) (hq11 : 11 < q) :
    (q ∣ 1 + 2 ^ n.factorization 2 ∨ q ∣ 1 + 11 ^ n.factorization 11) ∨
    ∃ p ∈ n.primeFactors, 11 < p ∧ n.factorization p = 1 ∧ q < p ∧ q ∣ 1+p := by
  have qp := Nat.prime_of_mem_primeFactors hq
  have hd := (Nat.dvd_of_mem_primeFactors hq).mul_left 2
  rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn] at hd
  obtain ⟨p,hp,hdiv⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp hd
  by_cases h2 : p = 2
  · exact Or.inl (Or.inl (h2 ▸ hdiv))
  by_cases h11 : p = 11
  · exact Or.inl (Or.inr (h11 ▸ hdiv))
  have pp := Nat.prime_of_mem_primeFactors hp
  have hf : n.factorization p = 1 := by
    have hpos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    by_contra hne
    exact h11 ((hs p).mp ⟨pp,h2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  rw [hf, pow_one] at hdiv
  have le := Nat.le_of_dvd (by omega : 0 < 1+p) hdiv
  have lt : q < p := by
    obtain ⟨a,ha⟩ := pp.odd_of_ne_two h2
    obtain ⟨b,hb⟩ := qp.odd_of_ne_two (by omega)
    by_contra! h
    have eq : p = q := by omega
    have hd1 := (Nat.dvd_add_left (eq ▸ dvd_refl q : q ∣ p)).mp hdiv
    exact qp.ne_one (Nat.dvd_one.mp hd1)
  exact Or.inr ⟨p,hp,by omega,hf,lt,hdiv⟩

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    let P := n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1
    let L := P.filter fun q => ∀ r ∈ P, ¬r ∣ 1+q
    ∀ q ∈ P, (q ∣ 1 + 2 ^ n.factorization 2 ∨ q ∣ 1 + 11 ^ n.factorization 11) →
      ∃ d ≤ B, ∃ f : ℕ → ℕ, f 0 ∈ L ∧ f d = q ∧
      ∀ i < d, f i ∈ P ∧ f (i+1) ∈ P ∧ f i ∣ 1+f (i+1)

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    let P := n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1
    let L := P.filter fun q => ∀ r ∈ P, ¬r ∣ 1+q
    ∀ q ∈ P, (∃ p ∈ P, ∃ r ∈ P, r ≠ q ∧ q ∣ 1+p ∧ r ∣ 1+p) →
      ∃ d ≤ B, ∃ f : ℕ → ℕ, f 0 ∈ L ∧ f d = q ∧
      ∀ i < d, f i ∈ P ∧ f (i+1) ∈ P ∧ f i ∣ 1+f (i+1)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hs h6 he ha h20 h28 h7 h13 hrough
  let P := n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1
  let L := P.filter fun p => ∀ r ∈ P, ¬r ∣ 1+p
  let reach := fun (K x : ℕ) => ∃ d ≤ K, ∃ f : ℕ → ℕ, f 0 ∈ L ∧ f d = x ∧
    ∀ i < d, f i ∈ P ∧ f (i+1) ∈ P ∧ f i ∣ 1+f (i+1)
  have extend_bound {K J x : ℕ} (h : reach K x) (hle : K ≤ J) : reach J x := by
    obtain ⟨d,hd,rest⟩ := h
    exact ⟨d,hd.trans hle,rest⟩
  change ∀ q ∈ P, reach (max A B) q
  intro q hq
  by_contra hfail
  let bad := P.filter fun x => ¬reach (max A B) x
  have hbad : bad.Nonempty := ⟨q,Finset.mem_filter.mpr ⟨hq,hfail⟩⟩
  let x := bad.max' hbad
  obtain ⟨hxP,hx⟩ := Finset.mem_filter.mp (bad.max'_mem hbad)
  change x ∈ P at hxP
  change ¬reach (max A B) x at hx
  obtain ⟨hxpf,hx11,_⟩ := Finset.mem_filter.mp hxP
  rcases seed_or_supplier hn hs hxpf hx11 with seed | ⟨p,hpf,hp11,hp1,hxp,hdiv⟩
  · exact hx (extend_bound (hA n hn hs h6 he ha h20 h28 h7 h13 hrough x hxP seed) (le_max_left _ _))
  have hpP : p ∈ P := Finset.mem_filter.mpr ⟨hpf,hp11,hp1⟩
  have hpath : reach (max A B) p := by
    by_contra h
    have hpb : p ∈ bad := Finset.mem_filter.mpr ⟨hpP,h⟩
    exact (not_le_of_gt hxp) (bad.le_max' p hpb)
  obtain ⟨d,hd,f,hstart,hend,edges⟩ := hpath
  cases d with
  | zero =>
    have terminal := (Finset.mem_filter.mp hstart).2
    exact terminal x hxP (hend.symm ▸ hdiv)
  | succ i =>
    obtain ⟨hprev,_,hlast⟩ := edges i (by omega)
    rw [hend] at hlast
    by_cases heq : f i = x
    · exact hx ⟨i,by omega,f,hstart,heq,fun j hj => edges j (by omega)⟩
    · exact hx (extend_bound (hB n hn hs h6 he ha h20 h28 h7 h13 hrough x hxP
        ⟨p,hpP,f i,hprev,heq,hdiv,hlast⟩) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
