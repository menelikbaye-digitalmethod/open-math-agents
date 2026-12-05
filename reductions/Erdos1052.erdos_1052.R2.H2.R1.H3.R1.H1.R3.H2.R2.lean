import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3

-- Credit: @donghanee
-- uses note #267421
/-! Split singleton-child chains into their two recurrent residue classes modulo five.
For a clean edge p+1=2^u q with endpoints 1 modulo three, u is odd. Reading
from child to parent, the only cycles of the nonzero residue graph modulo five
are the loops at 1 and 3. The proof bounds the number of exceptional vertices
from the prime valuations of the balance equation. The clean-edge description
follows CataP97 (note 267421). The related interior_unary_mod_five lemma in
Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1.H3.R1 gives two of the local transitions. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H2_R2

open Finset
open scoped BigOperators

private theorem count_hits {a b d : ℕ} {T : Finset ℕ} (hd : d ≠ 0)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ d)
    (bal : (2^a+1)*(∏ p ∈ T, (1+p)) = 2^b*d*(∏ p ∈ T, p))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    (T.filter fun p => r ∣ p+1).card ≤ d.factorization r + 1 := by
  classical
  let C := T.filter fun p => r ∣ p+1
  have hpow : r^C.card ∣ ∏ p ∈ T, (1+p) := by
    have h := prod_dvd_prod_of_dvd (s := C) (fun _ => r) (fun p : ℕ => 1+p) (by
      intro p hp
      simpa only [Nat.add_comm] using (mem_filter.mp hp).2)
    exact (by simpa using h : r^C.card ∣ ∏ p ∈ C, (1+p)).trans
      (prod_dvd_prod_of_subset C T _ (filter_subset _ _))
  have hall := dvd_mul_of_dvd_right hpow (2^a+1)
  rw [bal] at hall
  have hn : (∏ p ∈ T, p) ≠ 0 := prod_ne_zero_iff.mpr (fun p hp => (hT p hp).1.ne_zero)
  have ht : (2^b : ℕ) ≠ 0 := by positivity
  have hnd : ¬ r ∣ 2^b := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
  have v := (hr.pow_dvd_iff_le_factorization (mul_ne_zero (mul_ne_zero ht hd) hn)).mp hall
  rw [Nat.factorization_mul (mul_ne_zero ht hd) hn, Nat.factorization_mul ht hd,
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd,
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1.factorization_prime_prod (fun p hp => (hT p hp).1) r] at v
  change C.card ≤ _
  split at v <;> omega

private theorem edge_data {T : Finset ℕ} {p q : ℕ}
    (hT : ∀ t ∈ T, t.Prime ∧ t ≠ 2) (hp : p ∈ T)
    (edge : T.filter (fun r => r ∣ p+1) = {q}) :
    q ∈ T ∧ q ∣ p+1 ∧ q < p := by
  have hm : q ∈ T.filter (fun r => r ∣ p+1) := by rw [edge]; simp
  obtain ⟨hq,hdiv⟩ := mem_filter.mp hm
  refine ⟨hq,hdiv,?_⟩
  have hqp := (hT q hq).1
  have oddq := hqp.odd_of_ne_two (hT q hq).2
  have oddp := (hT p hp).1.odd_of_ne_two (hT p hp).2
  have le := Nat.le_of_dvd (by omega : 0 < p+1) hdiv
  have ne : q ≠ p := by
    intro eq
    subst q
    have one : p ∣ 1 := by simpa using Nat.dvd_sub hdiv (dvd_refl p)
    exact hqp.not_dvd_one one
  obtain ⟨x,hx⟩ := oddq
  obtain ⟨y,hy⟩ := oddp
  omega

private theorem pure_edge {a b d l p q : ℕ} {T : Finset ℕ} (hd : d ≠ 0)
    (hl : d.primeFactors = {l}) (clean : ¬l ∣ p+1)
    (hT : ∀ t ∈ T, t.Prime ∧ t ≠ 2 ∧ ¬t ∣ d)
    (bal : (2^a+1)*(∏ t ∈ T, (1+t)) = 2^b*d*(∏ t ∈ T, t))
    (hp : p ∈ T) (edge : T.filter (fun r => r ∣ p+1) = {q}) :
    ∃ u : ℕ, p+1 = 2^u*q := by
  obtain ⟨hq,hm,_⟩ := edge_data (fun t ht => ⟨(hT t ht).1,(hT t ht).2.1⟩) hp edge
  obtain ⟨m,he⟩ := hm
  have mulright : p+1 ∣ 2^b*d*(∏ t ∈ T, t) := by
    rw [← bal]
    exact dvd_mul_of_dvd_right (by simpa only [Nat.add_comm] using
      (dvd_prod_of_mem (fun t : ℕ => 1+t) hp)) _
  have hm0 : m ≠ 0 := by rintro rfl; simp at he
  have hu := Nat.eq_prime_pow_of_unique_prime_dvd hm0 (p := 2) (by
    intro s hs hsm
    by_contra hs2
    have hsp : s ∣ p+1 := he ▸ dvd_mul_of_dvd_right hsm q
    have hall := hsp.trans mulright
    rcases hs.dvd_mul.mp hall with hab | ht
    · rcases hs.dvd_mul.mp hab with htwo | hsd
      · exact hs2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp (hs.dvd_of_dvd_pow htwo))
      · have hmem := Nat.mem_primeFactors.mpr ⟨hs,hsd,hd⟩
        rw [hl, mem_singleton] at hmem
        exact clean (hmem ▸ hsp)
    · obtain ⟨t,ht,hst⟩ := (hs.prime.dvd_finsetProd_iff id).mp ht
      have est := (Nat.prime_dvd_prime_iff_eq hs (hT t ht).1).mp hst
      have hsf : s ∈ T.filter (fun t => t ∣ p+1) := mem_filter.mpr ⟨est ▸ ht, hsp⟩
      have eq : s = q := mem_singleton.mp (edge ▸ hsf)
      have hqm : q ∣ m := eq ▸ hsm
      apply OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3.StrippedForestTransfer.support_square_not_dvd hT hq (b := b)
      apply dvd_trans _ mulright
      rw [he,pow_two]
      exact Nat.mul_dvd_mul_left q hqm)
  exact ⟨m.primeFactorsList.length, by calc
    p+1 = q*m := he
    _ = 2^m.primeFactorsList.length*q := by simpa only [Nat.mul_comm] using congrArg (q * ·) hu⟩

private theorem clean_residues {p : ℕ} (hp : p.Prime) (hbig : 5 < p)
    (h3 : ¬3 ∣ p+1) : p%3 = 1 ∧ p%5 ≠ 0 := by
  have h (r : ℕ) (hr : r.Prime) (small : r < p) : ¬r ∣ p := fun hh =>
    (Nat.ne_of_lt small) ((Nat.prime_dvd_prime_iff_eq hr hp).mp hh)
  have three := h 3 (by decide) (by omega)
  have five := h 5 (by decide) hbig
  omega

set_option maxHeartbeats 1200000 in
private theorem edge_classes {p q u : ℕ} (edge : p+1 = 2^u*q)
    (p3 : p%3 = 1) (q3 : q%3 = 1) (p5 : p%5 ≠ 0) (q5 : q%5 ≠ 0) :
    (p%5 = 1 ∧ q%5 = 1 ∧ u%4 = 1) ∨ (p%5 = 3 ∧ q%5 = 3 ∧ u%4 = 3) ∨
    (q%5 = 4 ∧ (p%5 = 1 ∨ p%5 = 2)) ∨
    (q%5 = 1 ∧ p%5 = 2) ∨ (q%5 = 2 ∧ p%5 = 3) := by
  have hpow : 2^u ≡ 2^(u%4) [MOD 15] := by
    calc
      2^u = (2^4)^(u/4) * 2^(u%4) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      _ ≡ 1^(u/4) * 2^(u%4) [MOD 15] :=
        ((by decide : 2^4 ≡ 1 [MOD 15]).pow (u/4)).mul_right _
      _ = _ := by simp
  have h : p+1 ≡ 2^(u%4)*q [MOD 15] := edge ▸ hpow.mul_right q
  have h3 := h.of_dvd (by decide : 3 ∣ 15)
  have h5 := h.of_dvd (by decide : 5 ∣ 15)
  change (p+1)%3 = (2^(u%4)*q)%3 at h3
  change (p+1)%5 = (2^(u%4)*q)%5 at h5
  rw [Nat.add_mod, p3, Nat.mul_mod, q3] at h3
  rw [Nat.add_mod, Nat.mul_mod] at h5
  have table : ∀ (i : Fin 4) (j k : Fin 5), j.val ≠ 0 → k.val ≠ 0 →
      (1+1%3)%3 = (2^i.val%3*1)%3 →
      (j.val+1%5)%5 = (2^i.val%5*k.val)%5 →
      (j.val = 1 ∧ k.val = 1 ∧ i.val = 1) ∨ (j.val = 3 ∧ k.val = 3 ∧ i.val = 3) ∨
      (k.val = 4 ∧ (j.val = 1 ∨ j.val = 2)) ∨ (k.val = 1 ∧ j.val = 2) ∨
      (k.val = 2 ∧ j.val = 3) := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  exact table ⟨u%4,Nat.mod_lt _ (by decide)⟩ ⟨p%5,Nat.mod_lt _ (by decide)⟩
    ⟨q%5,Nat.mod_lt _ (by decide)⟩ p5 q5 h3 h5

private theorem cut_counts (E : Finset ℕ) {q p : ℕ} (lt : q < p) :
    let cut := fun x => (E.filter (· < x)).card + (E.filter (· ≤ x)).card
    cut q ≤ cut p ∧ ((q ∈ E ∨ p ∈ E) → cut q < cut p) := by
  classical
  dsimp only
  have left : E.filter (· < q) ⊆ E.filter (· < p) :=
    fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, lt_trans (mem_filter.mp hx).2 lt⟩
  have right : E.filter (· ≤ q) ⊆ E.filter (· ≤ p) :=
    fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, le_trans (mem_filter.mp hx).2 lt.le⟩
  have l := card_le_card left
  have r := card_le_card right
  refine ⟨by omega, ?_⟩
  rintro (hq|hp)
  · have a : q ∈ E.filter (· < p) := mem_filter.mpr ⟨hq,lt⟩
    have b : q ∉ E.filter (· < q) := by simp
    have s := card_lt_card (Finset.ssubset_iff_of_subset left |>.mpr ⟨q,a,b⟩)
    omega
  · have a : p ∈ E.filter (· ≤ p) := mem_filter.mpr ⟨hp,le_rfl⟩
    have b : p ∉ E.filter (· ≤ q) := by simp [Nat.not_le_of_lt lt]
    have s := card_lt_card (Finset.ssubset_iff_of_subset right |>.mpr ⟨p,a,b⟩)
    omega

def H1 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    d.primeFactors.card = 1 →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    ∃ D : ℕ, ∀ a : ℕ, max 5 k ≤ a → ∀ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) →
      ∃ rank : ℕ → ℕ, (∀ p ∈ T, rank p ≤ D) ∧
        ∀ p ∈ T, ∀ q : ℕ, q ∈ T → p % 5 = 1 → q % 5 = 1 →
            (∃ j : ℕ, p + 1 = 2 ^ (4 * j + 1) * q) → rank q < rank p

def H2 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    d.primeFactors.card = 1 →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    ∃ D : ℕ, ∀ a : ℕ, max 5 k ≤ a → ∀ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) →
      ∃ rank : ℕ → ℕ, (∀ p ∈ T, rank p ≤ D) ∧
        ∀ p ∈ T, ∀ q : ℕ, q ∈ T → p % 5 = 3 → q % 5 = 3 →
            (∃ j : ℕ, p + 1 = 2 ^ (4 * j + 3) * q) → rank q < rank p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3.H2 := by
  classical
  intro one three d k hdOdd hd hdk hkd hcard hno
  obtain ⟨B₁,one⟩ := one d k hdOdd hd hdk hkd hcard hno
  obtain ⟨B₃,three⟩ := three d k hdOdd hd hdk hkd hcard hno
  obtain ⟨l,hl⟩ := card_eq_one.mp hcard
  have hld : l ∈ d.primeFactors := by simp [hl]
  obtain ⟨lp,ld,_⟩ := Nat.mem_primeFactors.mp hld
  have ln : l ≠ 2 := by rintro rfl; exact hdOdd.not_two_dvd_nat ld
  let K := d.factorization l + 1 + (d.factorization 3 + 1) + 6
  let B := B₁ + 3 + B₃
  refine ⟨(K+K)*(B+1)+B,?_⟩
  intro a ha T hT bal
  obtain ⟨r₁,b₁,h₁⟩ := one a ha T hT bal
  obtain ⟨r₃,b₃,h₃⟩ := three a ha T hT bal
  let L := T.filter (fun p => l ∣ p+1)
  let N := T.filter (fun p => 3 ∣ p+1)
  let S := T ∩ range 6
  let E := (L ∪ N) ∪ S
  have hL : L.card ≤ d.factorization l + 1 := count_hits (by omega) hT bal lp ln
  have hN : N.card ≤ d.factorization 3 + 1 := count_hits (by omega) hT bal (by decide) (by decide)
  have hS : S.card ≤ 6 := by simpa using card_le_card (inter_subset_right (s₁ := T) (s₂ := range 6))
  have hE : E.card ≤ K := (card_union_le (L ∪ N) S).trans
    (Nat.add_le_add ((card_union_le L N).trans (Nat.add_le_add hL hN)) hS)
  have facts (x : ℕ) (hx : x ∈ T) (clean : x ∉ E) : (¬l ∣ x+1) ∧ x%3 = 1 ∧ x%5 ≠ 0 := by
    have hlx : ¬l ∣ x+1 := fun h => clean (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)))
    have h3x : ¬3 ∣ x+1 := fun h => clean (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)))
    have hbig : 5 < x := by
      by_contra! hs
      exact clean (mem_union_right _ (mem_inter.mpr ⟨hx,mem_range.mpr (by omega)⟩))
    exact ⟨hlx,clean_residues (hT x hx).1 hbig h3x⟩
  let cut := fun x : ℕ => (E.filter (· < x)).card + (E.filter (· ≤ x)).card
  let phase := fun x : ℕ =>
    if x%5 = 1 then 1+r₁ x else if x%5 = 2 then B₁+2 else if x%5 = 3 then B₁+3+r₃ x else 0
  have phaseBound (p : ℕ) (hp : p ∈ T) : phase p ≤ B := by
    have := b₁ p hp
    have := b₃ p hp
    dsimp [phase,B]
    split_ifs <;> omega
  refine ⟨fun p => cut p*(B+1)+phase p,?_,?_⟩
  · intro p hp
    have c : cut p ≤ K+K := Nat.add_le_add
      ((card_le_card (filter_subset _ _)).trans hE) ((card_le_card (filter_subset _ _)).trans hE)
    exact Nat.add_le_add (Nat.mul_le_mul_right _ c) (phaseBound p hp)
  · intro p hp q edge
    obtain ⟨hq,_,lt⟩ := edge_data (fun t ht => ⟨(hT t ht).1,(hT t ht).2.1⟩) hp edge
    obtain ⟨hle,hlt⟩ := cut_counts E lt
    by_cases hit : q ∈ E ∨ p ∈ E
    · have sharp : cut q < cut p := hlt hit
      calc
        cut q*(B+1)+phase q < cut q*(B+1)+(B+1) :=
          Nat.add_lt_add_left (Nat.lt_succ_of_le (phaseBound q hq)) _
        _ = (cut q+1)*(B+1) := (Nat.succ_mul _ _).symm
        _ ≤ cut p*(B+1) := Nat.mul_le_mul_right _ sharp
        _ ≤ _ := Nat.le_add_right _ _
    obtain ⟨pclean,p3,p5⟩ := facts p hp (fun h => hit (Or.inr h))
    obtain ⟨_,q3,q5⟩ := facts q hq (fun h => hit (Or.inl h))
    obtain ⟨u,hu⟩ := pure_edge (by omega) hl pclean hT bal hp edge
    apply Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right (B+1) hle)
    rcases edge_classes hu p3 q3 p5 q5 with ⟨P,Q,U⟩ | ⟨P,Q,U⟩ | ⟨Q,P|P⟩ | ⟨Q,P⟩ | ⟨Q,P⟩
    · have e : p+1 = 2^(4*(u/4)+1)*q := by rwa [show 4*(u/4)+1=u by omega]
      have hh := h₁ p hp q hq P Q ⟨u/4,e⟩
      simp [phase,P,Q,hh]
    · have e : p+1 = 2^(4*(u/4)+3)*q := by rwa [show 4*(u/4)+3=u by omega]
      have hh := h₃ p hp q hq P Q ⟨u/4,e⟩
      simp [phase,P,Q,hh]
    · simp [phase,P,Q]
    · simp [phase,P,Q]
    · have hb := b₁ q hq
      simp [phase,P,Q]
      omega
    · simp [phase,P,Q]
      omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H2_R2
