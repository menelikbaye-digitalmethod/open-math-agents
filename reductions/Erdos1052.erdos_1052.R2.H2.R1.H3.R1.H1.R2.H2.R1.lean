import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! A finite supplier certificate detects repeated odd primes in the balance for the canonical tail. Every collision must be absorbed by the unique prime of the denominator. The 22 certificates exclude odd multiples of their respective base exponents. Counting odd prime factors with multiplicity balances the seed and excess factors in shifted primes against the denominator and Mersenne vertices. Distinct Mersenne vertices also have distinct dyadic valuations, giving a quadratic upper bound on their number. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

def H1 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    d.primeFactors.card = 1 →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    {a : ℕ | let u := 2^a+1
      let P := fun x : ℕ => x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ d)
      let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
      let T := step^[a] (P u)
      let f := fun p : ℕ => Ω (ordCompl[2] (1+p))
      max 5 k ≤ a ∧ ¬u.Coprime d ∧ (∀ p, p.Prime → p^2 ∣ u → p ∣ d) ∧
      (∀ m ∈ ({12,14,24,26,30,35,46,50,55,65,66,74,75,83,95,99,102,110,122,123,135,144} : Finset ℕ), ¬ (m ∣ a ∧ Odd (a/m))) ∧
      2 ≤ Ω d ∧ 2 ≤ Ω u ∧ (∀ p ∈ T, 1 < ordCompl[2] (1+p)) ∧ Ω u ≤ Ω d ∧
      (∑ p ∈ T, (f p-1)) = Ω d - Ω u ∧
      (∑ p ∈ T, (1+p).factorization 2) = a+1-k ∧
      u*(∏ z ∈ T, (1+z)) = 2^(a+1-k)*d*(∏ z ∈ T, z)}.Finite

def H2 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    d.primeFactors.card = 1 →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    {a : ℕ | let u := 2^a+1
      let P := fun x : ℕ => x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ d)
      let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
      let T := step^[a] (P u)
      let f := fun p : ℕ => Ω (ordCompl[2] (1+p))
      let M := T.filter (fun p => ordCompl[2] (1+p) = 1)
      max 5 k ≤ a ∧ ¬u.Coprime d ∧ (∀ p, p.Prime → p^2 ∣ u → p ∣ d) ∧
      (∀ m ∈ ({12,14,24,26,30,35,46,50,55,65,66,74,75,83,95,99,102,110,122,123,135,144} : Finset ℕ), ¬ (m ∣ a ∧ Odd (a/m))) ∧
      M.Nonempty ∧ Ω u + (∑ p ∈ T, (f p-1)) = Ω d + M.card ∧
      M.card*(M.card+1) + 2*T.card ≤ 2*(a+1-k) ∧
      (∑ p ∈ T, (1+p).factorization 2) = a+1-k ∧
      u*(∏ z ∈ T, (1+z)) = 2^(a+1-k)*d*(∏ z ∈ T, z)}.Finite

lemma blocked {b u h d r q : ℕ} {T E : Finset ℕ}
    (ht : ∀ z ∈ T, z.Prime ∧ z ≠ 2) (bal : u*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T, z))
    (oneprime : ∀ p, p.Prime → p ∣ d → p=r) (hb : b ∣ u)
    (generated : ∀ p ∈ E, p.Prime ∧ p ≠ 2 ∧
      (p ∣ b ∨ ∃ z ∈ E, p < z ∧ p ∣ 1+z))
    (hq : q.Prime) (hq2 : q ≠ 2) (hit : q^2 ∣ b*(∏ z ∈ E, (1+z))) :
    r ∈ insert q E := by
  classical
  by_contra hr
  have sub : E ⊆ T := by
    by_contra hn
    obtain ⟨y,hyE,hyT⟩ := Finset.not_subset.mp hn
    let D := E \ T
    have hD : D.Nonempty := ⟨y,Finset.mem_sdiff.mpr ⟨hyE,hyT⟩⟩
    let x := D.max' hD
    have hx := Finset.mem_sdiff.mp (show x ∈ D by exact Finset.max'_mem _ _)
    obtain ⟨hp,h2,hs⟩ := generated x hx.1
    have hnd : ¬x ∣ d := fun hd => hr (Finset.mem_insert_of_mem ((oneprime x hp hd) ▸ hx.1))
    apply hx.2
    apply (OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2.flow ht bal hp h2 hnd).mpr
    rcases hs with h | ⟨z,hz,hxz,hd⟩
    · exact Or.inl (h.trans hb)
    · refine Or.inr ⟨z,?_,hxz,hd⟩
      by_contra hnt
      exact hxz.not_ge (Finset.le_max' D z (Finset.mem_sdiff.mpr ⟨hz,hnt⟩))
  have he : (∏ z ∈ E, (1+z)) ∣ ∏ z ∈ T, (1+z) := Finset.prod_dvd_prod_of_subset E T _ sub
  have hqd := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2.square_obstruction (fun z hz => (ht z hz).1) hq hq2 bal
    (hit.trans (Nat.mul_dvd_mul hb he))
  exact hr (Finset.mem_insert.mpr (Or.inl (oneprime q hq hqd).symm))

lemma obstruction_table {a h d : ℕ} {T : Finset ℕ}
    (ht : ∀ z ∈ T, z.Prime ∧ z ≠ 2) (hd : d ≠ 0) (hc : d.primeFactors.card=1)
    (bal : (2^a+1)*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T,z)) :
    ∀ m ∈ ({12,14,24,26,30,35,46,50,55,65,66,74,75,83,95,99,102,110,122,123,135,144} : Finset ℕ), ¬ (m ∣ a ∧ Odd (a/m)) := by
  classical
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hc
  have oneprime (p : ℕ) (hp : p.Prime) (h : p ∣ d) : p=r := by
    simpa [hr] using (Nat.mem_primeFactors.mpr ⟨hp,h,hd⟩ : p ∈ d.primeFactors)
  have run (m : ℕ) (rows : List (ℕ × List ℕ)) (hm : m ∣ a ∧ Odd (a/m))
      (valid : ∀ row ∈ rows, row.1.Prime ∧ row.1 ≠ 2 ∧
        (∀ p ∈ row.2.toFinset, p.Prime ∧ p ≠ 2 ∧
          (p ∣ 2^m+1 ∨ ∃ z ∈ row.2.toFinset, p < z ∧ p ∣ 1+z)) ∧
        row.1^2 ∣ (2^m+1)*(∏ z ∈ row.2.toFinset,(1+z)))
      (empty : ∀ x ∈ (rows.flatMap fun row => row.1 :: row.2),
        ∃ row ∈ rows, x ∉ row.1 :: row.2)
      (ne : rows ≠ []) : False := by
    have hb : 2^m+1 ∣ 2^a+1 := by
      have eq := Nat.mul_div_cancel' hm.1
      calc
        2^m+1 ∣ (2^m)^(a/m)+1 := by simpa only [one_pow] using hm.2.nat_add_dvd_pow_add_pow (2^m) 1
        _ = 2^a+1 := by rw [← pow_mul,eq]
    have allRows (row) (hrw : row ∈ rows) : r ∈ row.1 :: row.2 := by
      obtain ⟨hq,hq2,hgen,hit⟩ := valid row hrw
      simpa using (blocked ht bal oneprime hb hgen hq hq2 hit)
    obtain ⟨row,hrow⟩ := List.exists_mem_of_ne_nil rows ne
    obtain ⟨row',hrow',miss⟩ := empty r (List.mem_flatMap.mpr ⟨row,hrow,allRows row hrow⟩)
    exact miss (allRows row' hrow')
  intro m hm bad
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact run 12 [(3, [17]), (11, [241])] bad (by decide +kernel) (by decide +kernel) (by decide)
  · exact run 14 [(5, [29]), (3, [5, 113]), (3, [29, 113])] bad (by decide +kernel) (by decide +kernel) (by decide)
  · exact run 24 [(7, [97]), (13, [337, 673])] bad (by decide +kernel) (by decide +kernel) (by decide)
  · exact run 26 [(3, [53]), (5, [79, 157])] bad (by decide +kernel) (by decide +kernel) (by decide)
  · exact run 30 [(5, []), (7, [13, 41])] bad (by decide +kernel) (by decide +kernel) (by decide)
  · exact run 35 [(3, [11]), (11, [43]), (3, [281])] bad (by decide +kernel) (by decide +kernel) (by decide)
  · exact run 46 [(13, [1013]), (5, [139, 277])] bad (by decide +kernel) (by decide +kernel) (by decide)
  · exact run 50 [(5, []), (3, [17, 101])] bad (by decide +kernel) (by decide +kernel) (by decide)
  · exact run 55 [(11, []), (3, [683])] bad (by decide +kernel) (by decide +kernel) (by decide)
  · exact run 65 [(3, [11]), (3, [131]), (11, [131])] bad (by decide +kernel) (by decide +kernel) (by decide)
  · exact run 66 [(5, [199, 397]), (7, [13, 2113])] bad (by decide +kernel) (by decide +kernel) (by decide)
  · exact run 74 [(5, [149]), (3, [593])] bad (by decide +kernel) (by decide +kernel) (by decide)
  · exact run 75 [(3, []), (7, [83, 251, 331])] bad (by decide +kernel) (by decide +kernel) (by decide)
  · exact run 83 [(5, [499]), (3, [1163])] bad (by decide +kernel) (by decide +kernel) (by decide)
  · exact run 95 [(3, [11]), (7, [41, 163, 2281])] bad (by decide +kernel) (by decide +kernel) (by decide)
  · exact run 99 [(3, []), (19, [683])] bad (by decide +kernel) (by decide +kernel) (by decide)
  · exact run 102 [(5, [409]), (3, [953])] bad (by decide +kernel) (by decide +kernel) (by decide)
  · exact run 110 [(5, []), (7, [41, 2113])] bad (by decide +kernel) (by decide +kernel) (by decide)
  · exact run 122 [(3, [1709]), (5, [1709]), (3, [5, 23, 367, 733])] bad (by decide +kernel) (by decide +kernel) (by decide)
  · exact run 123 [(3, []), (5, [19, 37, 739])] bad (by decide +kernel) (by decide +kernel) (by decide)
  · exact run 135 [(3, []), (5, [19, 29, 811])] bad (by decide +kernel) (by decide +kernel) (by decide)
  · exact run 144 [(7, [97, 193]), (17, [577, 1153])] bad (by decide +kernel) (by decide +kernel) (by decide)


lemma count_product (S : Finset ℕ) (f : ℕ → ℕ) (hn : ∀ p ∈ S, f p ≠ 0) :
    Ω (∏ p ∈ S, f p) = ∑ p ∈ S, Ω (f p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert z S hz ih =>
    have hS (p) (hp : p ∈ S) := hn p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hz,Finset.sum_insert hz,
      cardFactors_mul (hn _ (Finset.mem_insert_self ..)) (Finset.prod_ne_zero_iff.mpr hS),ih hS]

lemma split_shift (p : ℕ) :
    Ω (1+p) = (1+p).factorization 2 + Ω (ordCompl[2] (1+p)) := by
  have hh := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
  calc
    Ω (1+p) = Ω (2^(1+p).factorization 2 * (ordCompl[2] (1+p))) := congrArg _ hh.symm
    _ = _ := by rw [cardFactors_mul (by positivity) (Nat.ordCompl_pos 2 (by omega)).ne',
      cardFactors_apply_prime_pow Nat.prime_two]

lemma odd_count_budget {u d h : ℕ} {T : Finset ℕ} (hu : Odd u) (hd : Odd d)
    (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (bal : u*(∏ p ∈ T, (1+p)) = 2^h*d*(∏ p ∈ T,p)) :
    let f := fun p : ℕ => Ω (ordCompl[2] (1+p))
    let M := T.filter (fun p => ordCompl[2] (1+p) = 1)
    (∑ p ∈ T, (1+p).factorization 2) = h ∧
      Ω u + (∑ p ∈ T, (f p - 1)) = Ω d + M.card := by
  classical
  let f := fun p : ℕ => Ω (ordCompl[2] (1+p))
  let M := T.filter (fun p => ordCompl[2] (1+p) = 1)
  change _ = h ∧ Ω u + _ = Ω d + M.card
  have nh (p : ℕ) (_hp : p ∈ T) : 1+p ≠ 0 := by omega
  have nz (p : ℕ) (hp : p ∈ T) := (ht p hp).1.ne_zero
  have nP := Finset.prod_ne_zero_iff.mpr nh
  have nT := Finset.prod_ne_zero_iff.mpr nz
  have nu := hu.pos.ne'
  have nd := hd.pos.ne'
  have n2 : (2:ℕ)^h ≠ 0 := by positivity
  have haz (p : ℕ) (hp : p ∈ T) : p.factorization 2=0 :=
    Nat.factorization_eq_zero_of_not_dvd ((ht p hp).1.odd_of_ne_two (ht p hp).2).not_two_dvd_nat
  have htwo := congrArg (fun x : ℕ => x.factorization 2) bal
  simp only [Nat.factorization_mul nu nP,Nat.factorization_mul (mul_ne_zero n2 nd) nT,
    Nat.factorization_mul n2 nd,Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hu.not_two_dvd_nat,
    Nat.factorization_eq_zero_of_not_dvd hd.not_two_dvd_nat,
    Nat.factorization_prod_apply nh,Nat.factorization_prod_apply nz,
    Finset.sum_eq_zero haz,add_zero,zero_add] at htwo
  refine ⟨htwo,?_⟩
  have cnt := congrArg (fun x : ℕ => Ω x) bal
  simp only [cardFactors_mul nu nP,cardFactors_mul (mul_ne_zero n2 nd) nT,
    cardFactors_mul n2 nd,cardFactors_apply_prime_pow Nat.prime_two,count_product T _ nh,
    count_product T _ nz] at cnt
  have ones : (∑ p ∈ T, Ω p) = T.card := by
    calc
      _ = ∑ _ ∈ T, 1 := Finset.sum_congr rfl (fun p hp => cardFactors_apply_prime (ht p hp).1)
      _ = _ := by simp
  rw [ones] at cnt
  have shift : (∑ p ∈ T, Ω (1+p)) = h + ∑ p ∈ T, f p := by
    simp only [split_shift,Finset.sum_add_distrib,htwo,f]
  rw [shift] at cnt
  have idn (p : ℕ) : f p + (if ordCompl[2] (1+p) = 1 then 1 else 0) = (f p-1)+1 := by
    by_cases hp : ordCompl[2] (1+p) = 1
    · simp [f,hp]
    · have hpos := Nat.ordCompl_pos 2 (by omega : 1+p ≠ 0)
      have hf : 0 < f p := cardFactors_pos_iff_one_lt.mpr (by omega)
      simp [hp]; omega
  have summed := Finset.sum_congr (s₁ := T) rfl (fun p _ => idn p)
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, smul_eq_mul, mul_one] at summed
  change (∑ p ∈ T, f p) + M.card = (∑ p ∈ T, (f p-1)) + T.card at summed
  change Ω u + (∑ p ∈ T, (f p-1)) = Ω d + M.card
  clear * - cnt summed
  omega

lemma triangular {S : Finset ℕ} (hS : ∀ i ∈ S, 2 ≤ i) :
    S.card * (S.card+1) ≤ 2 * ∑ i ∈ S, (i-1) := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have na : a ∉ S := fun h => (ha _ h).false
    have a2 := hS a (Finset.mem_insert_self ..)
    have S2 (i) (hi : i ∈ S) := hS i (Finset.mem_insert_of_mem hi)
    have sub : S ⊆ Finset.Ico 2 a := fun i hi => Finset.mem_Ico.mpr ⟨S2 i hi,ha i hi⟩
    have card := Finset.card_le_card sub
    rw [Nat.card_Ico] at card
    rw [Finset.card_insert_of_notMem na,Finset.sum_insert na]
    have old := ih S2
    have aa : S.card + 1 ≤ a-1 := by omega
    nlinarith

lemma leaf_cost {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2) :
    let M := T.filter (fun p => ordCompl[2] (1+p) = 1)
    M.card * (M.card+1) + 2*T.card ≤ 2*∑ p ∈ T, (1+p).factorization 2 := by
  classical
  let M := T.filter (fun p => ordCompl[2] (1+p) = 1)
  let v := fun p : ℕ => (1+p).factorization 2
  change M.card * (M.card+1) + 2*T.card ≤ 2*∑ p ∈ T, v p
  have whole {p} (hp : p ∈ M) : 2^(v p) = 1+p := by
    have hh := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
    rw [(Finset.mem_filter.mp hp).2,mul_one] at hh
    exact hh
  have inj : Set.InjOn v M := by
    intro p hp q hq hv
    have eq := congrArg (fun t : ℕ => 2^t) hv
    rw [whole hp,whole hq] at eq
    omega
  have lower (p) (hp : p ∈ M) : 2 ≤ v p := by
    have h := whole hp
    have hp2 := (ht p (Finset.mem_filter.mp hp).1).1.two_le
    by_contra! hh
    rcases (by omega : v p=0 ∨ v p=1) with hh | hh <;> simp [hh] at h <;> omega
  have t := triangular (S := M.image v) (by
    intro i hi; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi; exact lower p hp)
  rw [Finset.card_image_of_injOn inj,Finset.sum_image (fun _ hx _ hy eq => inj hx hy eq)] at t
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (s:=T) (fun p => ordCompl[2] (1+p) = 1)) (f := fun p => v p-1)
    (by intros; omega)
  have pos (p) (hp : p ∈ T) : 1 ≤ v p := by
    apply (Nat.prime_two.dvd_iff_one_le_factorization (by omega : 1+p ≠ 0)).mp
    have := Nat.odd_iff.mp ((ht p hp).1.odd_of_ne_two (ht p hp).2)
    omega
  have split : (∑ p ∈ T, (v p-1)) + T.card = ∑ p ∈ T, v p := by
    calc
      _ = ∑ p ∈ T, ((v p-1)+1) := by simp [Finset.sum_add_distrib]
      _ = _ := Finset.sum_congr rfl (fun p hp => by have := pos p hp; omega)
  change (∑ p ∈ M, (v p-1)) ≤ _ at sub
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2.H2 := by
  intro hzero hpos d k hd hgt hlt h2d hcard hres
  apply ((hzero d k hd hgt hlt h2d hcard hres).union (hpos d k hd hgt hlt h2d hcard hres)).subset
  intro a ha
  let u := 2^a+1
  let P := fun x : ℕ => x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ d)
  let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
  let T := step^[a] (P u)
  let f := fun p : ℕ => Ω (ordCompl[2] (1+p))
  let M := T.filter (fun p => ordCompl[2] (1+p) = 1)
  obtain ⟨hmin,hmod,hcop,hsquare,hbal⟩ := ha
  change u*(∏ p ∈ T, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ T,p) at hbal
  have hprime (x p : ℕ) (hp : p ∈ P x) : p.Prime ∧ p ≠ 2 := by
    obtain ⟨h,h2,_⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors h,h2⟩
  have supports (t p : ℕ) (hp : p ∈ step^[t] (P u)) : p.Prime ∧ p ≠ 2 := by
    induction t with
    | zero => exact hprime u p hp
    | succ t ih =>
      rw [Function.iterate_succ_apply'] at hp
      rcases Finset.mem_union.mp hp with h | h
      · exact ih h
      · obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp h
        exact hprime _ _ hz
  have ht (p : ℕ) (hp : p ∈ T) := supports a p hp
  have ha0 : a ≠ 0 := by have := (le_max_left 5 k).trans hmin; omega
  have hu : Odd u := (Even.pow_of_ne_zero (even_two : Even (2:ℕ)) ha0).add_one
  have sieve := obstruction_table ht (by omega : d ≠ 0) hcard hbal
  have counts := odd_count_budget hu hd ht hbal
  obtain ⟨dyad,leaves⟩ := counts
  change Ω u + (∑ p ∈ T, (f p-1)) = Ω d + M.card at leaves
  by_cases hempty : M = ∅
  · left
    have hM := Finset.card_eq_zero.mpr hempty
    have hf (p) (hp : p ∈ T) : 1 < ordCompl[2] (1+p) := by
      have hh := Nat.ordCompl_pos 2 (by omega : 1+p ≠ 0)
      have hnot : p ∉ M := by simp [hempty]
      change p ∉ T.filter _ at hnot
      have hn : ordCompl[2] (1+p) ≠ 1 := fun he => hnot (Finset.mem_filter.mpr ⟨hp,he⟩)
      omega
    rw [hM,add_zero] at leaves
    have seed_small : Ω u ≤ Ω d := by clear * - leaves; omega
    have excess : (∑ p ∈ T, (f p-1)) = Ω d - Ω u := by clear * - leaves; omega
    have hka := (le_max_right 5 k).trans hmin
    have hdu : d < u := (hlt.trans_le (Nat.pow_le_pow_right (by decide) hka)).trans (Nat.lt_succ_self _)
    have hup : ¬ u.Prime := by
      intro hup
      have hnd : ¬ u ∣ d := fun h => hdu.not_ge (Nat.le_of_dvd (by omega) h)
      exact hcop (hup.coprime_iff_not_dvd.mpr hnd)
    have count_pos : 0 < Ω u := cardFactors_pos_iff_one_lt.mpr (by omega)
    have count_ne : Ω u ≠ 1 := fun h => hup (cardFactors_eq_one_iff_prime.mp h)
    have count_two : 2 ≤ Ω u := by omega
    exact ⟨hmin,hcop,hsquare,sieve,count_two.trans seed_small,count_two,hf,seed_small,excess,dyad,hbal⟩
  · right
    have h := leaf_cost ht
    change M.card*(M.card+1)+2*T.card ≤ 2*∑ p ∈ T, (1+p).factorization 2 at h
    rw [dyad] at h
    exact ⟨hmin,hcop,hsquare,sieve,Finset.nonempty_iff_ne_empty.mpr hempty,leaves,h,dyad,hbal⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H2_R1
