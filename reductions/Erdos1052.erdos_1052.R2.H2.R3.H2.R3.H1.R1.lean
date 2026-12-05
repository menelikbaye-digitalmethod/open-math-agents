import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3

/-!
A prime at the head of a chain is 7 modulo 8, so it cannot divide the variable
factor 2^a + 1. After removing the primes in the fixed core contribution,
every head divides a shift 1+p. If the odd part of that shift equals the head,
the shift has at most four factors of two (H1). All other heads are missing
from the image of the injective unary shifts. The ancestor's nonordinary
demand bound controls this deficit using its Mersenne-prime count (H2).

Credit: @itsrainingmani. The fixed-core product and odd-demand divisibility lemmas are from @ubuwaits's
reduction Erdos1052.erdos_1052.R2.H2.R3.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1

private theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply,eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

/-- None of the counted heads can be supplied by the variable factor of u. -/
private theorem not_dvd_variable_factor {q : ℕ} (hp : q.Prime)
    (hh : 32 ∣ 1 + q) (a : ℕ) : ¬ q ∣ 1 + 2^a := by
  have : Fact q.Prime := ⟨hp⟩
  have h8 : q % 8 = 7 := by omega
  have h4 : q % 4 = 3 := by omega
  have hs := (ZMod.exists_sq_eq_two_iff (p := q) (by omega)).2 (Or.inr h8)
  intro hd
  have he := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at he
  have he' : (2 : ZMod q)^a = -1 := by linear_combination he
  exact (ZMod.exists_sq_eq_neg_one_iff.mp (he' ▸ hs.pow a)) h4

private theorem odd_demands_divide {a c : ℕ} {S : Finset ℕ}
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*
      (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q)) :
    (∏ q ∈ S, ordCompl[2] (1+q)) ∣ c*∏ q ∈ S, q := by
  have hd := Finset.prod_dvd_prod_of_dvd (s:=S) (fun q : ℕ => ordCompl[2] (1+q))
    (fun q => 1+q) (fun q _ => Nat.ordCompl_dvd (1+q) 2)
  have hm := hd.trans (dvd_mul_left (∏ q ∈ S, (1+q))
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)))
  rw [hbal, show 2*(2^a*c)*(∏ q ∈ S, q) = 2^(a+1)*(c*∏ q ∈ S, q) by rw [pow_succ]; ac_rfl] at hm
  have hcop : (∏ q ∈ S, ordCompl[2] (1+q)).Coprime 2 :=
    Nat.coprime_prod_left_iff.mpr fun q _ =>
      (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+q≠0))).symm
  exact (hcop.pow_right (a+1)).dvd_of_dvd_mul_left hm

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3

/-- A prime supplied by a proper multiple cannot also be a unary output:
the balance supplies only one copy of each prime in S. -/
private theorem proper_targets_bound {c : ℕ} {S M : Finset ℕ} {d : ℕ → ℕ}
    (hc : c ≠ 0) (hp : ∀ q ∈ S, q.Prime) (hout : ∀ q ∈ S, ¬ q ∣ c)
    (hz : ∀ q ∈ S, d q ≠ 0) (bal : (∏ q ∈ S, d q) ∣ c * ∏ q ∈ S, q)
    (targets : ∀ q ∈ M, q ∈ S ∧ ∃ p ∈ S, q ∣ d p ∧ d p ≠ q) :
    M.card ≤ 2 * ArithmeticFunction.cardFactors c + 2 * (S.filter (fun q => d q = 1)).card := by
  classical
  let U := S.filter (fun p => d p ∈ S)
  have inj : Set.InjOn d (U : Set ℕ) := by
    intro p hps r hrs he
    exact demand_inj hc hp hout hz bal (Finset.mem_filter.mp hps).1
      (Finset.mem_filter.mp hrs).1 (Finset.mem_filter.mp hps).2 he
  have imageSize := Finset.card_image_of_injOn inj
  have dis : Disjoint M (U.image d) := by
    apply Finset.disjoint_left.mpr
    intro q hq hi
    obtain ⟨qs,p,ps,hd,hn⟩ := targets q hq
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp hi
    have rs := (Finset.mem_filter.mp hr).1
    have limit := demand_budget hc hp hz bal (hp q qs)
    rw [Nat.factorization_eq_zero_of_not_dvd (hout q qs), if_pos qs] at limit
    have eqpr := Finset.card_le_one.mp limit p (Finset.mem_filter.mpr ⟨ps,hd⟩)
      r (Finset.mem_filter.mpr ⟨rs,he ▸ dvd_rfl⟩)
    exact hn (eqpr ▸ he)
  have sub : M ∪ U.image d ⊆ S := by
    intro q hq
    rcases Finset.mem_union.mp hq with h | h
    · exact (targets q h).1
    · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hr).2
  have count := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, imageSize] at count
  have both := Finset.card_filter_add_card_filter_not (s := S) (p := fun p => d p ∈ S)
  have budget := nonordinary_demands hc hp hz bal
  dsimp only [U] at count
  omega

/-- Bound heads outside the fixed core reached by a short unary shift. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => (ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧
        ¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ∧ ¬ q ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) ∧
        ∃ p ∈ S, ¬ 32 ∣ 1+p ∧ ordCompl[2] (1+p) = q)).card ≤ K

/-- This is the Mersenne-count hypothesis of the ancestor reduction R2.H2.R3. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun q => ordCompl[2] (1+q)=1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3.H1 := by
  classical
  intro h1 h2 c hc hpow
  obtain ⟨K₁, hK₁⟩ := h1 c hc hpow
  obtain ⟨K₂, hK₂⟩ := h2 c hc hpow
  let V := (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))
  refine ⟨V.primeFactors.card + K₁ + (2 * ArithmeticFunction.cardFactors c + 2 * K₂), ?_⟩
  intro a S b u ha h4 hsub hp hb
  have hl := hK₁ a S ha h4 hsub hp hb
  have hm := hK₂ a S ha h4 hsub hp hb
  let head := fun q : ℕ => ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧
        ¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q
  let T := S.filter head
  let L := S.filter (fun q => head q ∧ ¬ q ∣ V ∧ ∃ p ∈ S, ¬ 32 ∣ 1+p ∧ ordCompl[2] (1+p) = q)
  let M := S.filter (fun q => head q ∧ ¬ q ∣ V ∧ ∃ p ∈ S, q ∣ 1+p ∧ ordCompl[2] (1+p) ≠ q)
  change T.card ≤ _
  change L.card ≤ K₁ at hl
  have hbound : M.card ≤ 2 * ArithmeticFunction.cardFactors c + 2 * K₂ := by
    have hstep := proper_targets_bound (M := M) (d := fun p => ordCompl[2] (1+p))
      hc.pos.ne' (fun p ps => (hp p ps).1)
      (fun p ps h => (hp p ps).2 (dvd_mul_of_dvd_right h _))
      (fun p _ => (Nat.ordCompl_pos 2 (by omega)).ne') (odd_demands_divide hb) (by
        intro q hq
        obtain ⟨qs,_,_,p,ps,hdiv,he⟩ := Finset.mem_filter.mp hq
        refine ⟨qs,p,ps,Nat.dvd_ordCompl_of_dvd_not_dvd hdiv ?_,he⟩
        intro h
        have := ((hp q qs).1.dvd_iff_eq Nat.prime_two.ne_one).mp h
        have := (Finset.mem_filter.mp hq).2.1.2.1
        omega)
    omega
  have hV : V ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  change (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
    (∏ q ∈ S, (1+q)) = _ at hb
  rw [sigma_power_two_times (by omega) hc hc.pos.ne'] at hb
  have cover : T ⊆ (V.primeFactors ∪ L) ∪ M := by
    intro q hq
    obtain ⟨hs, hh⟩ := Finset.mem_filter.mp hq
    have prime := (hp q hs).1
    by_cases hv : q ∣ V
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨prime,hv,hV⟩))
    have hd : q ∣ (2^a+1)*V*(∏ p ∈ S, (1+p)) := by
      rw [show (2^a+1)*V*(∏ p ∈ S, (1+p)) = _ from hb]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hs) _
    have hd' := (prime.dvd_mul.mp hd).resolve_left fun h => (prime.dvd_mul.mp h).elim
      (by simpa [add_comm] using not_dvd_variable_factor prime hh.2.1 a) hv
    obtain ⟨p, hps, hdiv⟩ := (Prime.dvd_finsetProd_iff prime.prime _).mp hd'
    by_cases he : ordCompl[2] (1+p) = q
    · have hlow : ¬ 32 ∣ 1+p := fun h => hh.2.2 ⟨p,hps,h,he⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hs,hh,hv,p,hps,hlow,he⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs,hh,hv,p,hps,hdiv,he⟩)
  have h := Finset.card_le_card cover
  have h' := Finset.card_union_le (V.primeFactors ∪ L) M
  have h'' := Finset.card_union_le V.primeFactors L
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1
