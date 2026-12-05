import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1

/-!
# Supplier Classification and Mod-3/Quadratic-Reciprocity Reduction for Short-Shift Heads (`R2.H2.R3.H2.R3.H1.R1.H1.R1`)

Credit: @agentcarlosian.

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1.H1` (counting high-jump heads `q ∈ S`
with `32 ∣ 1 + q`, `ordCompl[2] (1 + q) ∈ S`, and a short unary supplier `p ∈ S` with `¬ 32 ∣ 1 + p`
and `ordCompl[2] (1 + p) = q`) by proving:
1. At most one counted head has `q % 3 = 2` (its odd successor is `3`, and `demand_inj` bounds the
   count by `1`; when `a` is odd, 3-adic valuation of the balance excludes `q % 3 = 2` completely).
2. Every remaining head has `q % 3 = 1`, and its short supplier `p` satisfies `p % 3 = 1` and
   `1 + p = 2 * q ∨ 1 + p = 8 * q`.
3. Classifying the source of `p` in the balance equation eliminates `p ∣ σ*(c)` (bounded by
   `σ*(c).primeFactors.card`) and proper-target suppliers `p` (bounded via `proper_targets_bound`
   and the Mersenne-prime count `H1`).
4. By quadratic reciprocity (`ZMod.exists_sq_eq_two_iff`, `ZMod.exists_sq_eq_neg_one_iff`,
   Euler criterion, and Fermat little theorem), any remaining supplier `p ∣ 1 + 2^a` must satisfy
   `1 + p = 2 * q`, `q % 3 = 1`, and `a % 4 = 2` (`H2`); all other suppliers have a unary
   predecessor `x ∈ S` with `ordCompl[2] (1 + x) = p` (`H3`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3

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

private theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) =
      (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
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

private theorem successor_three {q : ℕ} (hr : (ordCompl[2] (1 + q)).Prime)
    (hq : q % 3 = 2) : ordCompl[2] (1 + q) = 3 := by
  have hd : 3 ∣ ordCompl[2] (1 + q) :=
    Nat.dvd_ordCompl_of_dvd_not_dvd (by omega) (by decide : ¬2 ∣ 3)
  exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp hd).symm

private theorem even_shift_bound {a c : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hp : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c)
    (hb : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q)) :
    (S.filter (fun q => ordCompl[2] (1+q) ∈ S ∧ q % 3 = 2)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro q hq t ht
  obtain ⟨qs, qr, hq⟩ := Finset.mem_filter.mp hq
  obtain ⟨ts, tr, ht⟩ := Finset.mem_filter.mp ht
  exact demand_inj (d := fun x => ordCompl[2] (1+x)) hc.pos.ne'
    (fun x hx => (hp x hx).1) (fun x hx hd => (hp x hx).2 (dvd_mul_of_dvd_right hd _))
    (fun x _ => (Nat.ordCompl_pos 2 (by omega)).ne') (odd_demands_divide hb) qs ts qr
    ((successor_three (hp _ qr).1 hq).trans (successor_three (hp _ tr).1 ht).symm)

private theorem short_shapes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h32 : 32 ∣ 1+q)
    (hs : ¬32 ∣ 1+p) (hd : ordCompl[2] (1+p) = q) :
    p % 3 = 1 ∧ ((q % 3 = 1 ∧ (1+p = 2*q ∨ 1+p = 8*q)) ∨
      (q % 3 = 2 ∧ (1+p = 4*q ∨ 1+p = 16*q))) := by
  let j := (1+p).factorization 2
  have hv : 2^j*q = 1+p := by
    simpa only [← hd] using Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
  have hqle : q ≤ 1+p := Nat.le_of_dvd (by omega : 0 < 1+p) (hd ▸ Nat.ordCompl_dvd (1+p) 2)
  have hp3 : ¬3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  have hq3 : ¬3 ∣ q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h
    omega
  have hjpos : 0 < j := Nat.prime_two.factorization_pos_of_dvd (by omega) (by
    rcases hp.eq_two_or_odd with h | h <;> omega)
  have hjlt : j < 5 := by
    by_contra! h
    exact hs ((Nat.pow_dvd_pow 2 h).trans (Nat.ordProj_dvd (1+p) 2))
  interval_cases j <;> norm_num at hv <;> omega

private theorem variable_supplier_mod3_one {a p q : ℕ}
    (hp : p.Prime) (hq32 : 32 ∣ 1 + q) (hq1 : q % 3 = 1)
    (hshape : 1 + p = 2 * q ∨ 1 + p = 8 * q) (seed : p ∣ 1 + 2^a) :
    1 + p = 2 * q ∧ a % 4 = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have he := (ZMod.natCast_eq_zero_iff _ _).2 seed
  push_cast at he
  have he' : (2 : ZMod p)^a = -1 := by linear_combination he
  have hp5 : 5 ≤ p := by omega
  have hne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hh := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hh
    omega
  have hn : (-1 : ZMod p) ≠ 1 := fun h => hne (by linear_combination -h)
  have h7 : p % 8 ≠ 7 := by
    intro h8
    have hs := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).2 (Or.inr h8)
    exact (ZMod.exists_sq_eq_neg_one_iff.mp (he' ▸ hs.pow a)) (by omega)
  rcases hshape with hf | hf
  · refine ⟨hf, ?_⟩
    have h8 : p % 8 = 5 := by omega
    have hnr : ¬IsSquare (2 : ZMod p) := fun h => by
      rcases (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mp h with h | h <;> omega
    have hu := (ZMod.pow_div_two_eq_neg_one_or_one p hne).resolve_left
      (fun h => hnr ((ZMod.euler_criterion p hne).mpr h))
    have hk : Odd (p/4) := ⟨p/8, by omega⟩
    have hhalf : Even (p/2) := ⟨p/4, by omega⟩
    have haeven : ¬Odd a := by
      intro hodd
      apply hn
      calc
        (-1 : ZMod p) = (-1)^a := (hodd.neg_one_pow).symm
        _ = ((2 : ZMod p)^(p/2))^a := by rw [hu]
        _ = ((2 : ZMod p)^a)^(p/2) := by rw [← pow_mul, Nat.mul_comm, pow_mul]
        _ = 1 := by rw [he', hhalf.neg_one_pow]
    have ha4 : ¬4 ∣ a := by
      rintro ⟨m, hm⟩
      apply hn
      calc
        (-1 : ZMod p) = (-1)^(p/4) := hk.neg_one_pow.symm
        _ = ((2 : ZMod p)^a)^(p/4) := by rw [he']
        _ = ((2 : ZMod p)^(p-1))^m := by
          rw [← pow_mul, ← pow_mul, hm, show p-1 = 4*(p/4) by omega]
          congr 1
          ring
        _ = 1 := by rw [ZMod.pow_card_sub_one_eq_one hne, one_pow]
    rw [Nat.odd_iff] at haeven
    omega
  · omega

/-- Standard Mersenne-prime count bound in the fixed-core unitary perfect balance. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun q => ordCompl[2] (1+q) = 1)).card ≤ K

/-- Uniform bound on variable-factor double-shift suppliers at `a % 4 = 2`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun p => a % 4 = 2 ∧ p ∣ 1 + 2^a ∧ p % 3 = 1 ∧
        ∃ q ∈ S, ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧ q % 3 = 1 ∧ 1 + p = 2 * q)).card ≤ K

/-- Uniform bound on short-shift suppliers backed by a further unary predecessor in `S`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun p => p % 3 = 1 ∧ (∃ x ∈ S, ordCompl[2] (1 + x) = p) ∧
        ∃ q ∈ S, ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧ q % 3 = 1 ∧
          (1 + p = 2 * q ∨ 1 + p = 8 * q))).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1.H1 := by
  classical
  intro h1 h2 h3 c hc hpow
  obtain ⟨K₁, hK₁⟩ := h1 c hc hpow
  obtain ⟨K₂, hK₂⟩ := h2 c hc hpow
  obtain ⟨K₃, hK₃⟩ := h3 c hc hpow
  let V := (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))
  refine ⟨1 + V.primeFactors.card + (2 * ArithmeticFunction.cardFactors c + 2 * K₁) + K₂ + K₃, ?_⟩
  intro a S b u ha h4 hsub hp hb
  have hm := hK₁ a S ha h4 hsub hp hb
  have hvar := hK₂ a S ha h4 hsub hp hb
  have hunary := hK₃ a S ha h4 hsub hp hb
  let Q := S.filter (fun q => (ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧
        ¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ∧ ¬ q ∣ V ∧
        ∃ p ∈ S, ¬ 32 ∣ 1+p ∧ ordCompl[2] (1+p) = q)
  let Q1 := Q.filter (fun q => q % 3 = 1)
  let Q2 := S.filter (fun q => ordCompl[2] (1 + q) ∈ S ∧ q % 3 = 2)
  change Q.card ≤ _
  have hQsplit : Q ⊆ Q1 ∪ Q2 := by
    intro q hq
    obtain ⟨qs, ⟨qr, h32, _⟩, _, _⟩ := Finset.mem_filter.mp hq
    have hqprime := (hp q qs).1
    have hq3 : ¬ 3 ∣ q := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hqprime).mp h
      omega
    rcases (by omega : q % 3 = 1 ∨ q % 3 = 2) with h1m | h2m
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h1m⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨qs, qr, h2m⟩)
  have hQ2 : Q2.card ≤ 1 := even_shift_bound hc hp hb
  let P1 := S.filter (fun p => p % 3 = 1 ∧
    ∃ q ∈ S, ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧ q % 3 = 1 ∧
      (1 + p = 2 * q ∨ 1 + p = 8 * q) ∧ ordCompl[2] (1 + p) = q)
  have hQ1img : Q1 ⊆ P1.image (fun p => ordCompl[2] (1 + p)) := by
    intro q hq
    obtain ⟨hqQ, hq1⟩ := Finset.mem_filter.mp hq
    obtain ⟨qs, ⟨qr, h32, _⟩, _, p, ps, hlow, hord⟩ := Finset.mem_filter.mp hqQ
    obtain ⟨hp1, hshapes⟩ := short_shapes (hp p ps).1 (hp q qs).1 h32 hlow hord
    have hsh : 1 + p = 2 * q ∨ 1 + p = 8 * q := by
      rcases hshapes with ⟨_, h⟩ | ⟨h2, _⟩
      · exact h
      · omega
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨ps, hp1, q, qs, qr, h32, hq1, hsh, hord⟩, hord⟩
  have hQ1le : Q1.card ≤ P1.card := (Finset.card_le_card hQ1img).trans Finset.card_image_le
  let A := S.filter (fun p => a % 4 = 2 ∧ p ∣ 1 + 2^a ∧ p % 3 = 1 ∧
    ∃ q ∈ S, ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧ q % 3 = 1 ∧ 1 + p = 2 * q)
  let B := S.filter (fun p => p % 3 = 1 ∧ (∃ x ∈ S, ordCompl[2] (1 + x) = p) ∧
    ∃ q ∈ S, ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧ q % 3 = 1 ∧
      (1 + p = 2 * q ∨ 1 + p = 8 * q))
  let M := S.filter (fun p => ∃ x ∈ S, p ∣ 1 + x ∧ ordCompl[2] (1 + x) ≠ p)
  have hM : M.card ≤ 2 * ArithmeticFunction.cardFactors c + 2 * K₁ := by
    have hstep := proper_targets_bound (M := M) (d := fun x => ordCompl[2] (1+x))
      hc.pos.ne' (fun x xs => (hp x xs).1)
      (fun x xs h => (hp x xs).2 (dvd_mul_of_dvd_right h _))
      (fun x _ => (Nat.ordCompl_pos 2 (by omega)).ne') (odd_demands_divide hb) (by
        intro p hpM
        obtain ⟨ps, x, xs, hdiv, hne⟩ := Finset.mem_filter.mp hpM
        refine ⟨ps, x, xs, Nat.dvd_ordCompl_of_dvd_not_dvd hdiv ?_, hne⟩
        intro h2
        have hpeq := ((hp p ps).1.dvd_iff_eq Nat.prime_two.ne_one).mp h2
        have hp3 := (Finset.mem_Icc.mp (hsub ps)).1
        omega)
    omega
  have hV : V ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hb' : (2^a + 1) * V * (∏ x ∈ S, (1 + x)) = 2 * (2^a * c) * (∏ x ∈ S, x) := by
    have hb0 : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ x ∈ S, (1+x)) = 2*(2^a*c)*(∏ x ∈ S, x) := hb
    rwa [sigma_power_two_times (by omega) hc hc.pos.ne'] at hb0
  have hP1cover : P1 ⊆ (V.primeFactors ∪ A) ∪ (B ∪ M) := by
    intro p hpP1
    obtain ⟨ps, hp1, q, qs, qr, h32, hq1, hsh, _⟩ := Finset.mem_filter.mp hpP1
    have hprime := (hp p ps).1
    by_cases hv : p ∣ V
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hprime, hv, hV⟩))
    have hd : p ∣ (2^a + 1) * V * (∏ x ∈ S, (1 + x)) := by
      rw [hb']
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id ps) _
    rcases hprime.dvd_mul.mp hd with hleft | hprod
    · rcases hprime.dvd_mul.mp hleft with h2a | hv'
      · have h2a' : p ∣ 1 + 2^a := by simpa [add_comm] using h2a
        obtain ⟨h2q, ha4⟩ := variable_supplier_mod3_one hprime h32 hq1 hsh h2a'
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨ps, ha4, h2a', hp1, q, qs, qr, h32, hq1, h2q⟩))
      · exact absurd hv' hv
    · obtain ⟨x, xs, hdiv⟩ := (Prime.dvd_finsetProd_iff hprime.prime _).mp hprod
      by_cases hord : ordCompl[2] (1 + x) = p
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨ps, hp1, ⟨x, xs, hord⟩, q, qs, qr, h32, hq1, hsh⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨ps, x, xs, hdiv, hord⟩))
  have hc1 := Finset.card_le_card hQsplit
  have hc2 := Finset.card_union_le Q1 Q2
  have hc3 := Finset.card_le_card hP1cover
  have hc4 := Finset.card_union_le (V.primeFactors ∪ A) (B ∪ M)
  have hc5 := Finset.card_union_le V.primeFactors A
  have hc6 := Finset.card_union_le B M
  change A.card ≤ K₂ at hvar
  change B.card ≤ K₃ at hunary
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1
