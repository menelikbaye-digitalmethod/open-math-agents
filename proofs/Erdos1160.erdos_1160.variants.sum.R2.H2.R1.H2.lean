import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1


-- Reduction Erdos1160.erdos_1160.variants.sum.R2.H2.R1.H2.R1 of step Erdos1160.erdos_1160.variants.sum.R2.H2.R1.H2
-- Credit: @gertjanvdgoot

/-!
Split the nilpotent orders n = 2^b * q (q odd, q > 1) with 7m/11 < b by the size of b.

* H1 (moderate two-part, b ≤ 3m/4): elementary. A nilpotent group is the product of its
  Sylow subgroups, the pc-presentation bound g(p^a)^6 ≤ p^(a^3) bounds every factor, and
  for b ≤ 3m/4 the total exponent is at most (c^3 + (1-c)^3 * 144/361)/6 * m^3 with c ≤ 3/4,
  about 0.0714 m^3, strictly below the Higman exponent 2/27 m^3 ≈ 0.0741 m^3 of g(2^(m-2)).
* H2 (large two-part, b > 3m/4): here the Sylow 2-subgroup has order 2^(m-2-s) with
  s < m/4, and the bound needs growth of g(2^k) between k = m-2-s and k = m-2, i.e. the
  sharp two-group enumeration (Li and Qiao, arXiv:2610.14509); this is the hard range.

main is a case split on 4 * v2(n) ≤ 3 * m.
-/

open Filter CategoryTheory Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H2_R1

/-- Nilpotent orders whose two-part exponent lies between 7m/11 and 3m/4. -/
def H1 : Prop := ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2^m),
  (¬ ∃ k : ℕ, n = 2^k) → 7*m < 11*n.factorization 2 → 4*n.factorization 2 ≤ 3*m →
  (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsNilpotent G}).ncard ≤
    2^(m-2)*g (2^(m-2))

/-- Nilpotent orders whose two-part exponent exceeds 3m/4 (and is not all of n). -/
def H2 : Prop := ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2^m),
  (¬ ∃ k : ℕ, n = 2^k) → 3*m < 4*n.factorization 2 →
  (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsNilpotent G}).ncard ≤
    2^(m-2)*g (2^(m-2))

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1.H2 := by
  intro moderate large
  filter_upwards [moderate, large] with m hmod hlarge
  intro n hn hnp hb
  by_cases h : 4 * n.factorization 2 ≤ 3 * m
  · exact hmod n hn hnp hb h
  · exact hlarge n hn hnp (by omega)

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H2_R1


namespace Child1











namespace OMA.PC

instance instNeZeroOfFactPrime (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩


structure PCData (p n : ℕ) (G : Type*) [Group G] where
  S : ℕ → Subgroup G
  a : ℕ → G
  S_zero : S 0 = ⊤
  S_anti : ∀ k, S (k + 1) ≤ S k
  card_S : ∀ k ≤ n, Nat.card (S k) = p ^ (n - k)
  a_mem : ∀ k, a k ∈ S k
  a_not_mem : ∀ k < n, a k ∉ S (k + 1)
  pow_mem : ∀ k, a k ^ p ∈ S (k + 1)
  central : ∀ k, ∀ g : G, ∀ x ∈ S k, g * x * g⁻¹ * x⁻¹ ∈ S (k + 1)

variable {p n : ℕ} {G : Type*} [Group G] {H : Type*} [Group H]




theorem exists_pcData [Fact p.Prime] [Finite G] (hG : Nat.card G = p ^ n) :
    Nonempty (PCData p n G) := by
  have hp : p.Prime := Fact.out
  induction n generalizing G with
  | zero =>
    exact ⟨{
      S := fun _ => ⊤
      a := fun _ => 1
      S_zero := rfl
      S_anti := fun _ => le_rfl
      card_S := fun k hk => by simp [hG]
      a_mem := fun _ => Subgroup.mem_top _
      a_not_mem := fun k hk => absurd hk (by omega)
      pow_mem := fun _ => Subgroup.mem_top _
      central := fun _ _ _ _ => Subgroup.mem_top _ }⟩
  | succ n ih =>
    
    obtain ⟨k, hk0, hk⟩ := IsPGroup.card_center_eq_prime_pow hG (Nat.succ_pos n)
    have hdvd : p ∣ Nat.card (Subgroup.center G) := by
      rw [hk]; exact dvd_pow_self p hk0.ne'
    obtain ⟨⟨z, hzc⟩, hz⟩ := exists_prime_orderOf_dvd_card' p hdvd
    rw [Subgroup.orderOf_mk] at hz
    set Z : Subgroup G := Subgroup.zpowers z with hZdef
    have hZc : Z ≤ Subgroup.center G := (Subgroup.zpowers_le).2 hzc
    have : Z.Normal := ⟨fun x hx g => by
      rw [Subgroup.mem_center_iff.1 (hZc hx) g, mul_inv_cancel_right]; exact hx⟩
    have hZcard : Nat.card Z = p := by rw [hZdef, Nat.card_zpowers, hz]
    have hQ : Nat.card (G ⧸ Z) = p ^ n := by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
      rw [hG, hZcard, pow_succ] at h
      exact (Nat.eq_of_mul_eq_mul_right hp.pos h).symm
    obtain ⟨dQ⟩ := ih hQ
    have hz1 : z ≠ 1 := by
      intro h; rw [h, orderOf_one] at hz; exact hp.one_lt.ne hz
    have hzZ : z ∈ Z := Subgroup.mem_zpowers z
    have hmk : ∀ x : G, (QuotientGroup.mk' Z x) = (x : G ⧸ Z) := fun _ => rfl
    have cardC : ∀ H : Subgroup (G ⧸ Z),
        Nat.card (H.comap (QuotientGroup.mk' Z)) = p * Nat.card H := by
      intro H
      rw [← hZcard]
      exact QuotientGroup.card_preimage_mk Z (H : Set (G ⧸ Z))
    have hSn : dQ.S n = ⊥ := by
      rw [← Subgroup.card_eq_one, dQ.card_S n le_rfl, Nat.sub_self, pow_zero]
    classical
    refine ⟨{
      S := fun k => if k ≤ n then (dQ.S k).comap (QuotientGroup.mk' Z) else ⊥
      a := fun k => if k < n then (dQ.a k).out else if k = n then z else 1
      S_zero := ?_, S_anti := ?_, card_S := ?_, a_mem := ?_, a_not_mem := ?_,
      pow_mem := ?_, central := ?_ }⟩
    · simp [dQ.S_zero]
    · intro k
      by_cases h1 : k + 1 ≤ n
      · simp only [h1, if_true, show k ≤ n by omega]
        exact Subgroup.comap_mono (dQ.S_anti k)
      · simp only [h1, if_false]; exact bot_le
    · intro k hk
      by_cases h1 : k ≤ n
      · simp only [h1, if_true]
        rw [cardC, dQ.card_S k h1, ← pow_succ']
        congr 1; omega
      · simp only [h1, if_false, Subgroup.card_bot]
        rw [show n + 1 - k = 0 by omega, pow_zero]
    · intro k
      by_cases h1 : k < n
      · simp only [h1, if_true, show k ≤ n by omega, Subgroup.mem_comap, hmk,
          QuotientGroup.out_eq']
        exact dQ.a_mem k
      · by_cases h2 : k = n
        · subst h2
          simp only [lt_irrefl, if_false, if_true, le_rfl, Subgroup.mem_comap, hSn]
          exact (QuotientGroup.eq_one_iff z).2 hzZ
        · simp only [h1, h2, if_false, show ¬ k ≤ n by omega]
          exact Subgroup.one_mem _
    · intro k hk
      by_cases h1 : k < n
      · simp only [h1, if_true, show k + 1 ≤ n by omega, Subgroup.mem_comap, hmk,
          QuotientGroup.out_eq']
        exact dQ.a_not_mem k h1
      · have h2 : k = n := by omega
        subst h2
        simp only [lt_irrefl, if_false, if_true, show ¬ k + 1 ≤ k by omega,
          Subgroup.mem_bot]
        exact hz1
    · intro k
      by_cases h1 : k < n
      · simp only [h1, if_true, show k + 1 ≤ n by omega, Subgroup.mem_comap, hmk]
        rw [QuotientGroup.mk_pow, QuotientGroup.out_eq']
        exact dQ.pow_mem k
      · by_cases h2 : k = n
        · subst h2
          simp only [lt_irrefl, if_false, if_true, show ¬ k + 1 ≤ k by omega,
            Subgroup.mem_bot]
          rw [← hz]; exact pow_orderOf_eq_one z
        · simp only [h1, h2, if_false, show ¬ k + 1 ≤ n by omega, one_pow]
          exact Subgroup.one_mem _
    · intro k g x hx
      by_cases h1 : k + 1 ≤ n
      · simp only [h1, if_true, show k ≤ n by omega, Subgroup.mem_comap] at hx ⊢
        simpa only [map_mul, map_inv] using dQ.central k _ _ hx
      · simp only [h1, if_false, Subgroup.mem_bot]
        have hxZ : x ∈ Z := by
          by_cases h2 : k ≤ n
          · have h3 : k = n := by omega
            subst h3
            simp only [h2, if_true, Subgroup.mem_comap, hSn, Subgroup.mem_bot, hmk] at hx
            exact (QuotientGroup.eq_one_iff x).1 hx
          · simp only [h2, if_false, Subgroup.mem_bot] at hx
            rw [hx]; exact Subgroup.one_mem _
        have hxc : x ∈ Subgroup.center G := hZc hxZ
        rw [Subgroup.mem_center_iff.1 hxc g]
        group




def nf (d : PCData p n G) (e : Fin n → Fin p) : G :=
  (List.ofFn fun i : Fin n => d.a i ^ (e i : ℕ)).prod

lemma S_le (d : PCData p n G) {i j : ℕ} (h : i ≤ j) : d.S j ≤ d.S i :=
  antitone_nat_of_succ_le d.S_anti h

lemma nf_mem_of_zero [Fact p.Prime] (d : PCData p n G) {k : ℕ} (e : Fin n → Fin p)
    (he : ∀ i : Fin n, i.val < k → e i = 0) : nf d e ∈ d.S k := by
  unfold nf
  apply Subgroup.list_prod_mem
  intro x hx
  rw [List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  by_cases hi : i.val < k
  · simp [he i hi]
  · exact Subgroup.pow_mem _ (S_le d (not_lt.mp hi) (d.a_mem i)) _

lemma dvd_of_pow_mem [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) {m : ℕ}
    (hm : d.a k ^ m ∈ d.S (k + 1)) : p ∣ m := by
  have hp : p.Prime := Fact.out
  by_contra h
  have hc : Nat.Coprime m p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
  apply d.a_not_mem k hk
  have hg := Nat.gcd_eq_gcd_ab m p
  rw [hc.gcd_eq_one, Nat.cast_one] at hg
  have : d.a k = (d.a k ^ m) ^ (Nat.gcdA m p) * (d.a k ^ p) ^ (Nat.gcdB m p) := by
    rw [← zpow_natCast, ← zpow_natCast (d.a k) p, ← zpow_mul, ← zpow_mul, ← zpow_add, ← hg,
      zpow_one]
  rw [this]
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hm _) (Subgroup.zpow_mem _ (d.pow_mem k) _)

lemma pow_mul_inj_aux [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) {e₁ e₂ : ℕ}
    (h12 : e₁ ≤ e₂) (h2 : e₂ < p) {y₁ y₂ : G} (hy₁ : y₁ ∈ d.S (k + 1)) (hy₂ : y₂ ∈ d.S (k + 1))
    (h : d.a k ^ e₁ * y₁ = d.a k ^ e₂ * y₂) : e₁ = e₂ := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h12
  rw [pow_add, mul_assoc, mul_right_inj] at h
  have hmem : d.a k ^ c ∈ d.S (k + 1) := by
    have : d.a k ^ c = y₁ * y₂⁻¹ := by rw [h]; group
    rw [this]; exact Subgroup.mul_mem _ hy₁ (Subgroup.inv_mem _ hy₂)
  have := dvd_of_pow_mem d hk hmem
  have hc : c = 0 := Nat.eq_zero_of_dvd_of_lt this (by omega)
  omega

lemma pow_mul_inj [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) {e₁ e₂ : ℕ}
    (h1 : e₁ < p) (h2 : e₂ < p) {y₁ y₂ : G} (hy₁ : y₁ ∈ d.S (k + 1)) (hy₂ : y₂ ∈ d.S (k + 1))
    (h : d.a k ^ e₁ * y₁ = d.a k ^ e₂ * y₂) : e₁ = e₂ := by
  rcases le_total e₁ e₂ with h12 | h12
  · exact pow_mul_inj_aux d hk h12 h2 hy₁ hy₂ h
  · exact (pow_mul_inj_aux d hk h12 h1 hy₂ hy₁ h.symm).symm

lemma update_zero_below [Fact p.Prime] {k : ℕ} (hk : k < n) (f : Fin n → Fin p)
    (hf : ∀ i : Fin n, i.val < k → f i = 0) :
    ∀ i : Fin n, i.val < k + 1 → Function.update f ⟨k, hk⟩ 0 i = 0 := by
  intro i hi
  by_cases hik : i = ⟨k, hk⟩
  · subst hik; simp
  · rw [Function.update_of_ne hik]
    exact hf i (by
      have : i.val ≠ k := fun h' => hik (Fin.ext h')
      omega)

lemma nf_split' [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) (e : Fin n → Fin p)
    (he : ∀ i : Fin n, i.val < k → e i = 0) :
    nf d e = d.a k ^ (e ⟨k, hk⟩ : ℕ) * nf d (Function.update e ⟨k, hk⟩ 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + (m + 1) := ⟨n - k - 1, by omega⟩
  have hnat : (Fin.natAdd k (0 : Fin (m + 1))) = ⟨k, hk⟩ := Fin.ext (by simp)
  have h1 : ∀ f : Fin (k + (m + 1)) → Fin p, (∀ i : Fin (k + (m + 1)), i.val < k → f i = 0) →
      (List.ofFn fun i : Fin k =>
        d.a ↑(i.castLE (Nat.le_add_right k (m + 1))) ^
          (f (i.castLE (Nat.le_add_right k (m + 1))) : ℕ)).prod = 1 := by
    intro f hf
    apply List.prod_eq_one
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    simp [hf (i.castLE (Nat.le_add_right k (m + 1))) i.isLt]
  unfold nf
  rw [List.ofFn_add (n := k) (m := m + 1), List.ofFn_add (n := k) (m := m + 1), List.prod_append, List.prod_append, h1 e he,
    h1 _ (fun i hi => update_zero_below hk e he i (by omega)), one_mul, one_mul,
    List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, hnat]
  simp only [Function.update_self, Fin.val_zero, pow_zero, one_mul]
  congr 2
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [Function.update_of_ne]
  intro h
  have := congrArg Fin.val h
  simp at this

lemma nf_injective_aux [Fact p.Prime] (d : PCData p n G) :
    ∀ j k : ℕ, j + k = n → ∀ e e' : Fin n → Fin p, (∀ i : Fin n, i.val < k → e i = 0) →
      (∀ i : Fin n, i.val < k → e' i = 0) → nf d e = nf d e' → e = e' := by
  intro j
  induction j with
  | zero =>
    intro k hk e e' he he' _
    funext i
    rw [he i (by omega), he' i (by omega)]
  | succ j ih =>
    intro k hjk e e' he he' h
    have hk : k < n := by omega
    rw [nf_split' d hk e he, nf_split' d hk e' he'] at h
    have hu := fun f hf => update_zero_below (p := p) hk f hf
    have hek := pow_mul_inj d hk (e ⟨k, hk⟩).isLt (e' ⟨k, hk⟩).isLt
      (nf_mem_of_zero d _ (hu e he)) (nf_mem_of_zero d _ (hu e' he')) h
    rw [hek, mul_right_inj] at h
    have hupd := ih (k + 1) (by omega) _ _ (hu e he) (hu e' he') h
    funext i
    by_cases hik : i = ⟨k, hk⟩
    · subst hik; exact Fin.ext hek
    · have := congrFun hupd i
      rwa [Function.update_of_ne hik, Function.update_of_ne hik] at this

theorem nf_bijective [Fact p.Prime] [Finite G] (d : PCData p n G) :
    Function.Bijective (nf d) := by
  refine Function.Injective.bijective_of_nat_card_le
    (fun e e' h => nf_injective_aux d n 0 (by omega) e e' (by simp) (by simp) h) ?_
  have := d.card_S 0 (Nat.zero_le _)
  rw [d.S_zero, Subgroup.card_top] at this
  rw [this]
  simp

theorem mem_S_iff [Fact p.Prime] [Finite G] (d : PCData p n G) {k : ℕ} (hk : k ≤ n)
    (e : Fin n → Fin p) : nf d e ∈ d.S k ↔ ∀ i : Fin n, i.val < k → e i = 0 := by
  constructor
  · intro h
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      have hk' : k < n := by omega
      have hz := ih (by omega) (S_le d (Nat.le_succ k) h)
      have hsplit := nf_split' d hk' e hz
      have hy := nf_mem_of_zero d _ (update_zero_below hk' e hz)
      have hmem : d.a k ^ (e ⟨k, hk'⟩ : ℕ) ∈ d.S (k + 1) := by
        have : d.a k ^ (e ⟨k, hk'⟩ : ℕ) =
            nf d e * (nf d (Function.update e ⟨k, hk'⟩ 0))⁻¹ := by
          rw [hsplit]; group
        rw [this]; exact Subgroup.mul_mem _ h (Subgroup.inv_mem _ hy)
      have hek : e ⟨k, hk'⟩ = 0 :=
        Fin.ext (Nat.eq_zero_of_dvd_of_lt (dvd_of_pow_mem d hk' hmem) (e _).isLt)
      intro i hi
      by_cases hik : i.val < k
      · exact hz i hik
      · have : i = ⟨k, hk'⟩ := Fin.ext (by simp; omega)
        rw [this, hek]
  · exact nf_mem_of_zero d e

theorem nf_split [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) (e : Fin n → Fin p)
    (he : ∀ i : Fin n, i.val < k → e i = 0) :
    nf d e = d.a k ^ (e ⟨k, hk⟩ : ℕ) * nf d (Function.update e ⟨k, hk⟩ 0) :=
  nf_split' d hk e he



noncomputable def coord [Fact p.Prime] [Finite G] (d : PCData p n G) : G → (Fin n → Fin p) :=
  (Equiv.ofBijective _ (nf_bijective d)).symm




abbrev Code (p n : ℕ) := (Fin n → Fin n → Fin p) × (Fin n → Fin n → Fin n → Fin p)


noncomputable def code [Fact p.Prime] [Finite G] (d : PCData p n G) : Code p n :=
  (fun i => coord d (d.a i ^ p),
   fun i j => if i < j then coord d ((d.a j)⁻¹ * ((d.a i)⁻¹ * d.a j * d.a i)) else 0)


def T (p n : ℕ) [Fact p.Prime] : Set (Code p n) :=
  {c | (∀ i t : Fin n, t.val ≤ i.val → c.1 i t = 0) ∧
       (∀ i j t : Fin n, (¬ i < j ∨ t.val ≤ j.val) → c.2 i j t = 0)}




section RigidHelpers

theorem nf_coord [Fact p.Prime] [Finite G] (d : PCData p n G) (g : G) : nf d (coord d g) = g :=
  Equiv.ofBijective_apply_symm_apply _ (nf_bijective d) g

theorem coord_nf [Fact p.Prime] [Finite G] (d : PCData p n G) (e : Fin n → Fin p) :
    coord d (nf d e) = e :=
  Equiv.ofBijective_symm_apply_apply _ (nf_bijective d) e

theorem nf_zero [Fact p.Prime] (d : PCData p n G) : nf d 0 = 1 := by
  simp [nf]

theorem coord_one [Fact p.Prime] [Finite G] (d : PCData p n G) : coord d 1 = 0 := by
  rw [← nf_zero d, coord_nf]

theorem mem_S_coord [Fact p.Prime] [Finite G] (d : PCData p n G) {k : ℕ} (hk : k ≤ n) (x : G) :
    x ∈ d.S k ↔ ∀ i : Fin n, i.val < k → coord d x i = 0 := by
  conv_lhs => rw [← nf_coord d x]
  exact mem_S_iff d hk _

theorem eq_one_of_mem_S_n [Fact p.Prime] [Finite G] (d : PCData p n G) {x : G}
    (hx : x ∈ d.S n) : x = 1 := by
  have h := (mem_S_coord d le_rfl x).1 hx
  have : coord d x = 0 := funext fun i => h i i.isLt
  rw [← nf_coord d x, this, nf_zero]

theorem upd_zero_vanish {k : ℕ} (hk : k < n) (c : Fin n → Fin p) [NeZero p]
    (hc : ∀ i : Fin n, i.val < k → c i = 0) :
    ∀ i : Fin n, i.val ≤ k → Function.update c ⟨k, hk⟩ 0 i = 0 := by
  intro i hi
  by_cases h : i = ⟨k, hk⟩
  · subst h; simp
  · rw [Function.update_of_ne h]
    exact hc i (by have : i.val ≠ k := fun h' => h (Fin.ext h'); omega)

theorem nf_update [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) (c : Fin n → Fin p)
    (hc : ∀ i : Fin n, i.val ≤ k → c i = 0) (v : ℕ) (hv : v < p) :
    nf d (Function.update c ⟨k, hk⟩ ⟨v, hv⟩) = d.a k ^ v * nf d c := by
  rw [nf_split d hk _ (fun i hi => ?_)]
  · rw [Function.update_self, Function.update_idem,
      Function.update_eq_self_iff.mpr (hc _ le_rfl).symm]
  · have hne : i ≠ ⟨k, hk⟩ := ne_of_lt (show i < ⟨k, hk⟩ from hi)
    rw [Function.update_of_ne hne]
    exact hc i hi.le

theorem decomp [Fact p.Prime] [Finite G] (d : PCData p n G) {k : ℕ} (hk : k < n) (x : G)
    (hx : x ∈ d.S k) : ∃ v < p, ∃ y ∈ d.S (k + 1), x = d.a k ^ v * y := by
  have hc : ∀ i : Fin n, i.val < k → coord d x i = 0 := (mem_S_coord d hk.le x).1 hx
  have hz := upd_zero_vanish hk (coord d x) hc
  refine ⟨(coord d x ⟨k, hk⟩).val, (coord d x ⟨k, hk⟩).isLt,
    nf d (Function.update (coord d x) ⟨k, hk⟩ 0), ?_, ?_⟩
  · rw [mem_S_iff d hk]
    intro i hi
    exact hz i (by omega)
  · rw [← nf_update d hk _ hz _ (coord d x ⟨k, hk⟩).isLt, Function.update_idem]
    simp [nf_coord]


theorem conj_mem' (d : PCData p n G) (m : ℕ) {x : G} (hx : x ∈ d.S m) (g : G) :
    g⁻¹ * x * g ∈ d.S m := by
  have := (d.S m).mul_mem (d.S_anti m (d.central m g⁻¹ x hx)) hx
  simpa [mul_assoc] using this

theorem conj_pow' (a c : G) (v : ℕ) : (a⁻¹ * c * a) ^ v = a⁻¹ * c ^ v * a := by
  induction v with
  | zero => simp
  | succ v ih => rw [pow_succ, ih, pow_succ]; group

theorem down_ind {P : ℕ → Prop} (k N : ℕ) (hN : P N)
    (hstep : ∀ m, k ≤ m → m < N → P (m + 1) → P m) : ∀ m, k ≤ m → m ≤ N → P m := by
  suffices ∀ d m, N - m = d → k ≤ m → m ≤ N → P m from fun m h1 h2 => this _ m rfl h1 h2
  intro d
  induction d with
  | zero =>
    intro m hd _ hm
    obtain rfl : m = N := by omega
    exact hN
  | succ d ih =>
    intro m hd hkm hm
    exact hstep m hkm (by omega) (ih (m + 1) (by omega) (by omega) (by omega))


noncomputable def phi [Fact p.Prime] [Finite G] [Finite H] (dG : PCData p n G)
    (dH : PCData p n H) : G → H :=
  fun x => nf dH (coord dG x)

variable [Fact p.Prime] [Finite G] [Finite H] (dG : PCData p n G) (dH : PCData p n H)

theorem phi_one : phi dG dH 1 = 1 := by
  simp only [phi, coord_one, nf_zero]

theorem phi_step {k : ℕ} (hk : k < n) {e : ℕ} (he : e < p) {y : G} (hy : y ∈ dG.S (k + 1)) :
    phi dG dH (dG.a k ^ e * y) = dH.a k ^ e * phi dG dH y := by
  have hc : ∀ i : Fin n, i.val ≤ k → coord dG y i = 0 := fun i hi =>
    (mem_S_coord dG (Nat.succ_le_of_lt hk) y).1 hy i (by omega)
  have h1 := nf_update dG hk (coord dG y) hc e he
  have h2 := nf_update dH hk (coord dG y) hc e he
  rw [nf_coord] at h1
  unfold phi
  rw [← h1, coord_nf, h2]

theorem phi_code_pow (h : code dG = code dH) {k : ℕ} (hk : k < n) :
    phi dG dH (dG.a k ^ p) = dH.a k ^ p := by
  have hc := congrFun (congrArg Prod.fst h) ⟨k, hk⟩
  dsimp only [code] at hc
  exact (congrArg (nf dH) hc).trans (nf_coord dH _)

theorem phi_conj_gen (h : code dG = code dH) {k j : ℕ} (hkj : k < j) (hj : j < n) :
    phi dG dH ((dG.a k)⁻¹ * dG.a j * dG.a k) = (dH.a k)⁻¹ * dH.a j * dH.a k := by
  have hk : k < n := by omega
  have hc := congrFun (congrFun (congrArg Prod.snd h) ⟨k, hk⟩) ⟨j, hj⟩
  dsimp only [code] at hc
  rw [if_pos (show (⟨k, hk⟩ : Fin n) < ⟨j, hj⟩ from hkj),
    if_pos (show (⟨k, hk⟩ : Fin n) < ⟨j, hj⟩ from hkj)] at hc
  have ht : (dG.a j)⁻¹ * ((dG.a k)⁻¹ * dG.a j * dG.a k) ∈ dG.S (j + 1) := by
    have := dG.central j (dG.a k)⁻¹ (dG.a j)⁻¹ (inv_mem (dG.a_mem j))
    rw [← inv_mem_iff]
    convert this using 1
    group
  have h1 : (dG.a k)⁻¹ * dG.a j * dG.a k =
      dG.a j ^ 1 * ((dG.a j)⁻¹ * ((dG.a k)⁻¹ * dG.a j * dG.a k)) := by
    rw [pow_one, mul_inv_cancel_left]
  have h2 : phi dG dH ((dG.a j)⁻¹ * ((dG.a k)⁻¹ * dG.a j * dG.a k)) =
      (dH.a j)⁻¹ * ((dH.a k)⁻¹ * dH.a j * dH.a k) :=
    (congrArg (nf dH) hc).trans (nf_coord dH _)
  rw [h1, phi_step dG dH hj (Fact.out : p.Prime).one_lt ht, h2, pow_one, mul_inv_cancel_left]

theorem hom_base : ∀ x ∈ dG.S n, ∀ x' ∈ dG.S n,
    phi dG dH (x * x') = phi dG dH x * phi dG dH x' := by
  intro x hx x' hx'
  rw [eq_one_of_mem_S_n dG hx, eq_one_of_mem_S_n dG hx', mul_one, phi_one, mul_one]

theorem hom_step (h : code dG = code dH) {k : ℕ} (hk : k < n)
    (ih : ∀ x ∈ dG.S (k + 1), ∀ x' ∈ dG.S (k + 1),
      phi dG dH (x * x') = phi dG dH x * phi dG dH x') :
    ∀ x ∈ dG.S k, ∀ x' ∈ dG.S k, phi dG dH (x * x') = phi dG dH x * phi dG dH x' := by
  have hpow : ∀ w ∈ dG.S (k + 1), ∀ e : ℕ, phi dG dH (w ^ e) = phi dG dH w ^ e := by
    intro w hw e
    induction e with
    | zero => simp [phi_one]
    | succ e ihe => rw [pow_succ, ih _ (pow_mem hw e) _ hw, ihe, pow_succ]
  have hsig : ∀ m, k + 1 ≤ m → m ≤ n → ∀ z ∈ dG.S m,
      phi dG dH ((dG.a k)⁻¹ * z * dG.a k) = (dH.a k)⁻¹ * phi dG dH z * dH.a k := by
    refine down_ind (P := fun m => ∀ z ∈ dG.S m,
      phi dG dH ((dG.a k)⁻¹ * z * dG.a k) = (dH.a k)⁻¹ * phi dG dH z * dH.a k) (k + 1) n ?_ ?_
    · intro z hz
      rw [eq_one_of_mem_S_n dG hz]
      simp [phi_one]
    · intro m hkm hmn ihm z hz
      obtain ⟨v, hv, y, hy, rfl⟩ := decomp dG hmn z hz
      have e1 : (dG.a k)⁻¹ * (dG.a m ^ v * y) * dG.a k =
          ((dG.a k)⁻¹ * dG.a m * dG.a k) ^ v * ((dG.a k)⁻¹ * y * dG.a k) := by
        rw [conj_pow']; group
      have hyk : y ∈ dG.S (k + 1) := S_le dG (by omega) hy
      have hamk : dG.a m ∈ dG.S (k + 1) := S_le dG hkm (dG.a_mem m)
      rw [e1, ih _ (pow_mem (conj_mem' dG _ hamk _) v) _ (conj_mem' dG _ hyk _),
        hpow _ (conj_mem' dG _ hamk _), phi_conj_gen dG dH h (by omega) hmn, ihm y hy,
        phi_step dG dH hmn hv hy, conj_pow']
      group
  have hsig1 := hsig (k + 1) le_rfl hk
  have hsigp : ∀ e : ℕ, ∀ z ∈ dG.S (k + 1),
      phi dG dH ((dG.a k ^ e)⁻¹ * z * dG.a k ^ e) = (dH.a k ^ e)⁻¹ * phi dG dH z * dH.a k ^ e := by
    intro e
    induction e with
    | zero => intro z hz; simp
    | succ e ihe =>
      intro z hz
      have : (dG.a k ^ (e + 1))⁻¹ * z * dG.a k ^ (e + 1) =
          (dG.a k)⁻¹ * ((dG.a k ^ e)⁻¹ * z * dG.a k ^ e) * dG.a k := by
        rw [pow_succ]; group
      rw [this, hsig1 _ (conj_mem' dG _ hz _), ihe z hz, pow_succ]
      group
  intro x hx x' hx'
  obtain ⟨v, hv, y, hy, rfl⟩ := decomp dG hk x hx
  obtain ⟨v', hv', y', hy', rfl⟩ := decomp dG hk x' hx'
  have hw : (dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y' ∈ dG.S (k + 1) :=
    mul_mem (conj_mem' dG _ hy _) hy'
  have hphiw : phi dG dH ((dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y') =
      (dH.a k ^ v')⁻¹ * phi dG dH y * dH.a k ^ v' * phi dG dH y' := by
    rw [ih _ (conj_mem' dG _ hy _) _ hy', hsigp v' y hy]
  have e1 : dG.a k ^ v * y * (dG.a k ^ v' * y') =
      dG.a k ^ (v + v') * ((dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y') := by
    rw [pow_add]; group
  have key : phi dG dH (dG.a k ^ (v + v') * ((dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y')) =
      dH.a k ^ (v + v') * phi dG dH ((dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y') := by
    by_cases hlt : v + v' < p
    · exact phi_step dG dH hk hlt hw
    · have e2 : dG.a k ^ (v + v') * ((dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y') =
          dG.a k ^ (v + v' - p) * (dG.a k ^ p * ((dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y')) := by
        rw [← mul_assoc (dG.a k ^ (v + v' - p)), ← pow_add, Nat.sub_add_cancel (by omega)]
      rw [e2, phi_step dG dH hk (by omega) (mul_mem (dG.pow_mem k) hw),
        ih _ (dG.pow_mem k) _ hw, phi_code_pow dG dH h hk, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (by omega)]
  rw [e1, key, hphiw, phi_step dG dH hk hv hy, phi_step dG dH hk hv' hy', pow_add]
  group

end RigidHelpers


theorem rigid [Fact p.Prime] [Finite G] [Finite H] (dG : PCData p n G) (dH : PCData p n H)
    (h : code dG = code dH) : Nonempty (G ≃* H) := by
  have h0 := down_ind (P := fun k => ∀ x ∈ dG.S k, ∀ x' ∈ dG.S k,
      phi dG dH (x * x') = phi dG dH x * phi dG dH x') 0 n (hom_base dG dH)
    (fun _ _ hm ih => hom_step dG dH h hm ih) 0 le_rfl (Nat.zero_le n)
  have hmul : ∀ x y : G, phi dG dH (x * y) = phi dG dH x * phi dG dH y := fun x y =>
    h0 x (by rw [dG.S_zero]; exact Subgroup.mem_top x) y (by rw [dG.S_zero]; exact Subgroup.mem_top y)
  have hbij : Function.Bijective (phi dG dH) :=
    (nf_bijective dH).comp (Equiv.ofBijective _ (nf_bijective dG)).symm.bijective
  exact ⟨MulEquiv.ofBijective (⟨phi dG dH, hmul⟩ : G →ₙ* H) hbij⟩




theorem choose_arith (n : ℕ) : 6 * (n.choose 2 + n.choose 3) + n = n ^ 3 := by
  have h2 : ∀ m : ℕ, 2 * m.choose 2 + m = m ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      nlinarith
  induction n with
  | zero => simp
  | succ m ih =>
    have := h2 m
    rw [Nat.choose_succ_succ m 2, Nat.choose_succ_succ m 1, Nat.choose_one_right]
    nlinarith

theorem code_mem_T [Fact p.Prime] [Finite G] (d : PCData p n G) : code d ∈ T p n := by
  have hnorm : ∀ k (g x : G), x ∈ d.S k → g * x * g⁻¹ ∈ d.S k := by
    intro k g x hx
    have h1 := d.central k g x hx
    have h2 := d.S_anti k h1
    have := (d.S k).mul_mem h2 hx
    simpa [mul_assoc] using this
  have hco : ∀ (x : G) (k : ℕ), k + 1 ≤ n → x ∈ d.S (k + 1) →
      ∀ t : Fin n, t.val ≤ k → coord d x t = 0 := by
    intro x k hk hx t ht
    have h := (mem_S_iff d hk (coord d x)).1 (by
      have : nf d (coord d x) = x := (Equiv.ofBijective _ (nf_bijective d)).apply_symm_apply x
      rw [this]; exact hx)
    exact h t (by omega)
  refine ⟨?_, ?_⟩
  · intro i t ht
    exact hco _ i (by omega) (d.pow_mem i) t (by omega)
  · intro i j t h
    show (if i < j then coord d ((d.a j)⁻¹ * ((d.a i)⁻¹ * d.a j * d.a i)) else 0) t = 0
    by_cases hij : i < j
    · rw [if_pos hij]
      have ht : t.val ≤ j.val := by
        rcases h with h | h
        · exact absurd hij h
        · exact h
      apply hco _ j (by omega) _ t ht
      have hz := d.central j (d.a i)⁻¹ (d.a j) (d.a_mem j)
      have hy := hnorm (j + 1) (d.a j)⁻¹ _ hz
      have : (d.a j)⁻¹ * ((d.a i)⁻¹ * d.a j * (d.a i)⁻¹⁻¹ * (d.a j)⁻¹) * (d.a j)⁻¹⁻¹
          = (d.a j)⁻¹ * ((d.a i)⁻¹ * d.a j * d.a i) := by group
      rw [this] at hy
      exact hy
    · rw [if_neg hij]; rfl

theorem sum_range_choose_two (m : ℕ) : ∑ i ∈ Finset.range m, i = m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ m 1, Nat.choose_one_right]; ring

theorem sum_range_choose_three (m : ℕ) : ∑ i ∈ Finset.range m, i.choose 2 = m.choose 3 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ m 2]; ring

theorem card_lt_fin (m : ℕ) (j : Fin m) : ∑ i : Fin m, (if i < j then 1 else 0 : ℕ) = j.val := by
  rw [Finset.sum_boole]
  have : (Finset.univ.filter (fun i : Fin m => i < j)) = Finset.Iio j := by
    ext x; simp
  simp [this]

theorem card_pairs (m : ℕ) :
    Fintype.card {x : Fin m × Fin m // x.1 < x.2} = m.choose 2 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right]
  simp only [card_lt_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) m, sum_range_choose_two]

theorem card_triples (m : ℕ) :
    Fintype.card {x : Fin m × Fin m × Fin m // x.1 < x.2.1 ∧ x.2.1 < x.2.2} = m.choose 3 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have key : ∀ t : Fin m, ∑ i : Fin m, ∑ j : Fin m,
      (if i < j ∧ j < t then 1 else 0 : ℕ) = t.val.choose 2 := by
    intro t
    rw [Finset.sum_comm]
    have : ∀ j : Fin m, ∑ i : Fin m, (if i < j ∧ j < t then 1 else 0 : ℕ)
        = if j < t then j.val else 0 := by
      intro j
      by_cases hj : j < t
      · simp only [hj, and_true, if_true]; exact card_lt_fin m j
      · simp [hj]
    simp only [this]
    simp only [Fin.lt_def]
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < t.val then j else 0) m]
    rw [← sum_range_choose_two, ← Finset.sum_filter]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext x; simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by omega, h⟩
  simp only [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl (fun i _ => Finset.sum_comm)).trans (Finset.sum_comm.trans ?_)
  simp only [key]
  rw [Fin.sum_univ_eq_sum_range (fun i => i.choose 2) m, sum_range_choose_three]

theorem T_ncard [Fact p.Prime] : (T p n).ncard = p ^ (n.choose 2 + n.choose 3) := by
  let Φ : T p n → (({x : Fin n × Fin n // x.1 < x.2}) → Fin p) ×
      (({x : Fin n × Fin n × Fin n // x.1 < x.2.1 ∧ x.2.1 < x.2.2}) → Fin p) :=
    fun c => (fun a => c.1.1 a.1.1 a.1.2, fun b => c.1.2 b.1.1 b.1.2.1 b.1.2.2)
  have hΦ : Function.Bijective Φ := by
    constructor
    · intro c c' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      apply Subtype.ext
      apply Prod.ext
      · funext i t
        by_cases hit : i < t
        · exact congrFun h1 ⟨(i, t), hit⟩
        · rw [c.2.1 i t (by simpa [not_lt] using hit), c'.2.1 i t (by simpa [not_lt] using hit)]
      · funext i j t
        by_cases hb : i < j ∧ j < t
        · exact congrFun h2 ⟨(i, j, t), hb⟩
        · have : ¬ i < j ∨ t.val ≤ j.val := by
            by_cases hij : i < j
            · right; have := not_and.1 hb hij; simpa [not_lt] using this
            · left; exact hij
          rw [c.2.2 i j t this, c'.2.2 i j t this]
    · rintro ⟨f, g⟩
      refine ⟨⟨(fun i t => if h : i < t then f ⟨(i, t), h⟩ else 0,
        fun i j t => if h : i < j ∧ j < t then g ⟨(i, j, t), h⟩ else 0), ?_, ?_⟩, ?_⟩
      · intro i t ht
        have : ¬ i < t := by simpa [not_lt] using ht
        simp [this]
      · intro i j t h
        have : ¬ (i < j ∧ j < t) := by
          rintro ⟨h1, h2⟩
          rcases h with h | h
          · exact h h1
          · exact absurd h2 (by simpa [not_lt] using h)
        simp [this]
      · apply Prod.ext
        · funext ⟨⟨i, t⟩, h⟩; simp [Φ, h]
        · funext ⟨⟨i, j, t⟩, h⟩; simp [Φ, h]
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective Φ hΦ)]
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, card_pairs, card_triples, pow_add]

end OMA.PC

namespace OMA.PC

open CategoryTheory


theorem g_le (p n : ℕ) [Fact p.Prime] :
    Erdos1160.g (p ^ n) ≤ p ^ (n.choose 2 + n.choose 3) := by
  classical
  rw [← T_ncard (p := p) (n := n)]
  unfold Erdos1160.g
  let f : Quotient (isIsomorphicSetoid FiniteGrp.{0}) → Code p n := fun c =>
    if h : Nat.card c.out = p ^ n then code (exists_pcData h).some else 0
  
  have card_eq : ∀ {X Y : FiniteGrp.{0}}, Nonempty (X ≅ Y) → Nat.card X = Nat.card Y := by
    rintro X Y ⟨e⟩
    exact Nat.card_congr ((forget FiniteGrp).mapIso e).toEquiv
  have out_card : ∀ G : FiniteGrp.{0}, Nat.card G = p ^ n →
      Nat.card (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G).out = p ^ n := by
    intro G hG
    rw [← hG]
    exact card_eq (Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G)
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_
  · rintro _ ⟨G, hG, rfl⟩
    simp only [f, dif_pos (out_card G hG)]
    exact code_mem_T _
  · rintro _ ⟨G₁, hG₁, rfl⟩ _ ⟨G₂, hG₂, rfl⟩ hf
    simp only [f, dif_pos (out_card G₁ hG₁), dif_pos (out_card G₂ hG₂)] at hf
    obtain ⟨e⟩ := rigid _ _ hf
    rw [← Quotient.out_eq (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G₁),
      ← Quotient.out_eq (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G₂)]
    exact Quotient.sound ⟨InducedCategory.isoMk (MulEquiv.toGrpIso e)⟩

end OMA.PC







namespace Erdos1160.Tables

open CategoryTheory


def orderClasses (n : ℕ) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  Quotient.mk _ '' {G : FiniteGrp.{0} | Nat.card G = n}


def GroupTable (n : ℕ) :=
  { t : Fin n → Fin n → Fin n // ∃ s : Group (Fin n), s.mul = t }

instance {n : ℕ} : Finite (GroupTable n) := by
  unfold GroupTable
  infer_instance


noncomputable abbrev model {n : ℕ} (t : GroupTable n) : FiniteGrp.{0} :=
  @FiniteGrp.of (Fin n) t.property.choose inferInstance


def product (G : FiniteGrp) (a b : G) : G := a * b

theorem model_mul {n : ℕ} (t : GroupTable n) (a b : Fin n) :
    product (model t) a b = t.val a b :=
  congrFun (congrFun t.property.choose_spec a) b


noncomputable def groupClass {n : ℕ} (t : GroupTable n) :
    Quotient (isIsomorphicSetoid FiniteGrp.{0}) :=
  Quotient.mk _ (model t)


theorem iso_of_mul_equiv {G H : FiniteGrp} (e : G ≃ H)
    (h : ∀ a b, e (product G a b) = product H (e a) (e b)) : Nonempty (G ≅ H) := by
  let f : G ≃* H := { e with map_mul' := h }
  exact ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) f.toGrpIso⟩


theorem range_groupClass (n : ℕ) : Set.range (@groupClass n) = orderClasses n := by
  ext c
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨model t, Nat.card_fin n, rfl⟩
  · rintro ⟨G, hG, rfl⟩
    let e : Fin n ≃ G := ((Nat.equivFinOfCardPos (α := G) Nat.card_pos.ne').trans
      (finCongr hG)).symm
    let law : Group (Fin n) := e.group
    let t : GroupTable n := ⟨law.mul, law, rfl⟩
    refine ⟨t, Quotient.sound ?_⟩
    apply iso_of_mul_equiv e
    intro a b
    exact (congrArg (fun z => e z) (model_mul t a b)).trans (e.apply_symm_apply (e a * e b))

theorem orderClasses_finite (n : ℕ) : (orderClasses n).Finite := by
  rw [← range_groupClass]
  exact Set.finite_range _

end Erdos1160.Tables



namespace Erdos1160.PresentationCount

open CategoryTheory


theorem card_le_of_fiber_bound {A B : Type*} [Finite A] [Finite B] (f : A → B)
    (M : ℕ) (h : ∀ b : B, Nat.card {a : A // f a = b} ≤ M) :
    Nat.card A ≤ Nat.card B * M := by
  classical
  let : Fintype B := Fintype.ofFinite B
  calc
    Nat.card A = ∑ b : B, Nat.card {a : A // f a = b} := by
      rw [← Nat.card_sigma]
      exact (Nat.card_congr (Equiv.sigmaFiberEquiv f)).symm
    _ ≤ ∑ _b : B, M := Finset.sum_le_sum (fun b _ => h b)
    _ = Nat.card B * M := by simp [Nat.card_eq_fintype_card]

end Erdos1160.PresentationCount

namespace Erdos1160.PresentationCount

open CategoryTheory


theorem card_le_of_relative_codes {A C : Type*} [Finite A] [Finite C] {n : ℕ}
    (X : A → FiniteGrp.{0}) (hN : ∀ a, Nat.card (X a) = n)
    (code : ∀ a b : A, (X a ≃* X b) → C)
    (sep : ∀ (a b r : A) (e : X a ≃* X r) (f : X b ≃* X r),
      code a r e = code b r f → a = b) :
    Nat.card A ≤ Erdos1160.g n * Nat.card C := by
  classical
  let classOf (a : A) : Tables.orderClasses n := ⟨Quotient.mk _ (X a), X a, hN a, rfl⟩
  let : Finite (Tables.orderClasses n) := (Tables.orderClasses_finite n).to_subtype
  apply card_le_of_fiber_bound classOf (Nat.card C)
  intro c
  let F := {a : A // classOf a = c}
  by_cases hn : Nonempty F
  · let r := Classical.choice hn
    have sameClass (a : F) : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (X a.val)
        = Quotient.mk _ (X r.val) :=
      congrArg Subtype.val (a.property.trans r.property.symm)
    let transport (a : F) : X a.val ≃* X r.val :=
      ((inducedFunctor FiniteGrp.toGrp).mapIso
        (Classical.choice (Quotient.exact (sameClass a)))).groupIsoToMulEquiv
    let encode (a : F) : C := code a.val r.val (transport a)
    exact Nat.card_le_card_of_injective encode (fun {a b} h =>
      Subtype.ext (sep a.val b.val r.val (transport a) (transport b) h))
  · have empty : IsEmpty F := not_nonempty_iff.mp hn
    change Nat.card F ≤ Nat.card C
    simp

end Erdos1160.PresentationCount

namespace Erdos1160Growth

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]


structure BilinearExtension (B : V →+ V →+ W) where
  base : V
  fiber : W

namespace BilinearExtension

variable {B : V →+ V →+ W}

theorem ext {x y : BilinearExtension B} (hb : x.base = y.base) (hf : x.fiber = y.fiber) : x = y := by
  cases x
  cases y
  simp_all

instance : Mul (BilinearExtension B) :=
  ⟨fun x y => ⟨x.base + y.base, x.fiber + y.fiber + B x.base y.base⟩⟩

instance : One (BilinearExtension B) := ⟨⟨0,0⟩⟩

instance : Inv (BilinearExtension B) :=
  ⟨fun x => ⟨-x.base, -x.fiber + B x.base x.base⟩⟩

@[simp] theorem mul_base (x y : BilinearExtension B) :
    (x*y).base = x.base + y.base := rfl
@[simp] theorem mul_fiber (x y : BilinearExtension B) :
    (x*y).fiber = x.fiber + y.fiber + B x.base y.base := rfl
@[simp] theorem inv_base (x : BilinearExtension B) : (x⁻¹).base = -x.base := rfl
@[simp] theorem inv_fiber (x : BilinearExtension B) :
    (x⁻¹).fiber = -x.fiber + B x.base x.base := rfl
@[simp] theorem one_base : (1 : BilinearExtension B).base = 0 := rfl
@[simp] theorem one_fiber : (1 : BilinearExtension B).fiber = 0 := rfl

instance : Group (BilinearExtension B) where
  mul_assoc x y z := by
    apply BilinearExtension.ext <;> simp [map_add] <;> abel
  one_mul x := by
    apply BilinearExtension.ext <;> simp
  mul_one x := by
    apply BilinearExtension.ext <;> simp
  inv_mul_cancel x := by
    apply BilinearExtension.ext <;> simp

def coordinateEquiv (B : V →+ V →+ W) : BilinearExtension B ≃ V × W where
  toFun x := (x.base, x.fiber)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card (B : V →+ V →+ W) :
    Nat.card (BilinearExtension B) = Nat.card V * Nat.card W := by
  rw [Nat.card_congr (coordinateEquiv B), Nat.card_prod]

open scoped commutatorElement

theorem commutator_formula (x y : BilinearExtension B) :
    ⁅x, y⁆ = ⟨0, B x.base y.base - B y.base x.base⟩ := by
  rw [commutatorElement_def]
  apply BilinearExtension.ext <;> simp [map_add, map_neg]
  abel

end BilinearExtension

end Erdos1160Growth

namespace Erdos1160Growth.BilinearExtension

open scoped commutatorElement

private theorem double_zero {s : ℕ} (w : Fin s → ZMod 2) : w+w = 0 := by
  funext i
  have h : ∀ z : ZMod 2, z+z = 0 := by decide
  exact h (w i)

theorem lift_square_eq_of_base_eq {V : Type*} [AddCommGroup V] {s : ℕ}
    {B : V →+ V →+ (Fin s → ZMod 2)} {a b : BilinearExtension B} (h : a.base = b.base) :
    a * a = b * b := by
  apply BilinearExtension.ext
  · simp only [mul_base, h]
  · simp only [mul_fiber, double_zero, zero_add, h]

theorem lift_commutator_eq_of_base_eq {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    {B : V →+ V →+ W} {a b c d : BilinearExtension B}
    (hac : a.base = c.base) (hbd : b.base = d.base) :
    ⁅a,b⁆ = ⁅c,d⁆ := by
  rw [commutator_formula, commutator_formula, hac, hbd]

end Erdos1160Growth.BilinearExtension

open scoped BigOperators commutatorElement

namespace Erdos1160Growth.SharpFamily

abbrev V (d : ℕ) := Fin d → ZMod 2
abbrev Slot (d s : ℕ) := (Σ i : Fin d, Fin i.val) ⊕ Fin (d-s)
abbrev Param (d s : ℕ) := Slot d s → V s

variable {d s : ℕ}

def basis {k : ℕ} (i : Fin k) : V k := Pi.single i 1

def entry (t : Param d s) (i j : Fin d) : V s :=
  if h : j < i then t (.inl ⟨i, ⟨j.val,h⟩⟩)
  else if i = j then
    if hl : i.val < s then basis ⟨i.val, hl⟩
    else t (.inr ⟨i.val - s, by have := i.isLt; omega⟩)
  else 0

theorem entry_fixed {t : Param d s} (i : Fin s) (hs : s ≤ d) :
    entry t (Fin.castLE hs i) (Fin.castLE hs i) = basis i := by
  simp [entry, i.isLt]

theorem entry_upper {t : Param d s} {i j : Fin d} (h : i < j) : entry t i j = 0 := by
  simp [entry, not_lt_of_ge (le_of_lt h), ne_of_lt h]

theorem entry_injective {t u : Param d s} (h : ∀ i j, entry t i j = entry u i j) : t = u := by
  funext k
  rcases k with ⟨i,j⟩ | k
  · let j' : Fin d := ⟨j.val, j.isLt.trans i.isLt⟩
    have hj : j' < i := j.isLt
    simpa [entry,hj,j'] using h i j'
  · have hk : s + k.val < d := by have := k.isLt; omega
    let i : Fin d := ⟨s + k.val, hk⟩
    have hi : ¬ i.val < s := by simp [i]
    simpa [entry,hi,i] using h i i

def form (t : Param d s) : V d →+ V d →+ V s where
  toFun a :=
    { toFun := fun b k => ∑ i, ∑ j, a i * b j * entry t i j k
      map_zero' := by funext k; simp
      map_add' := by
        intro b c
        funext k
        simp [mul_add, add_mul, Finset.sum_add_distrib] }
  map_zero' := by ext b k; simp
  map_add' := by
    intro a b
    ext c k
    simp [add_mul, Finset.sum_add_distrib]

abbrev G (t : Param d s) := BilinearExtension (form t)

def gen (t : Param d s) (i : Fin d) : G t := ⟨basis i, 0⟩
def Z (t : Param d s) (z : V s) : G t := ⟨0, z⟩

lemma eval_basis (t : Param d s) (i j : Fin d) :
    form t (basis i) (basis j) = entry t i j := by
  funext k
  change (∑ a, ∑ b, basis i a * basis j b * entry t a b k) = _
  simp [basis, Pi.single_apply, ite_mul, mul_ite, Finset.sum_ite_eq']

theorem double_zero {k : ℕ} (v : V k) : v + v = 0 := by
  funext j
  exact (show ∀ x : ZMod 2, x + x = 0 by decide) (v j)

theorem gen_sq (t : Param d s) (i : Fin d) : gen t i * gen t i = Z t (entry t i i) := by
  apply BilinearExtension.ext
  · exact double_zero (basis i)
  · change 0 + 0 + form t (basis i) (basis i) = entry t i i
    rw [zero_add, zero_add, eval_basis]

theorem gen_comm (t : Param d s) (i j : Fin d) (h : j < i) :
    ⁅gen t i, gen t j⁆ = Z t (entry t i j) := by
  rw [BilinearExtension.commutator_formula]
  apply BilinearExtension.ext
  · rfl
  · change form t (basis i) (basis j) - form t (basis j) (basis i) = _
    rw [eval_basis, eval_basis, entry_upper h, sub_zero]
    rfl

theorem Z_injective (t : Param d s) : Function.Injective (Z t) :=
  fun _ _ h => congrArg BilinearExtension.fiber h

theorem Z_add (t : Param d s) (u v : V s) : Z t (u + v) = Z t u * Z t v := by
  apply BilinearExtension.ext <;> simp [Z]

end Erdos1160Growth.SharpFamily

namespace Erdos1160Growth.SharpFamily

open scoped commutatorElement

variable {d s : ℕ}


theorem map_Z_agree {R : Type*} [Group R] {t u : Param d s}
    (e : G t →* R) (f : G u →* R)
    (h : ∀ i : Fin s, e (Z t (basis i)) = f (Z u (basis i))) (w : V s) :
    e (Z t w) = f (Z u w) := by
  have hz : e (Z t 0) = f (Z u 0) := e.map_one.trans f.map_one.symm
  induction w using Pi.single_induction with
  | zero => exact hz
  | add a b ha hb => rw [Z_add, Z_add, map_mul, map_mul, ha, hb]
  | single i x =>
    have bit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases bit x with rfl | rfl
    · simpa only [Pi.single_zero] using hz
    · exact h i


theorem recover_of_equal_base (hs : s ≤ d) (t u r : Param d s)
    (e : G t ≃* G r) (f : G u ≃* G r)
    (h : ∀ i : Fin d, (e (gen t i)).base = (f (gen u i)).base) : t = u := by
  have hsquare (i : Fin d) : e (Z t (entry t i i)) = f (Z u (entry u i i)) := by
    rw [← gen_sq, ← gen_sq, map_mul, map_mul]
    exact BilinearExtension.lift_square_eq_of_base_eq (h i)
  have hfix (i : Fin s) : e (Z t (basis i)) = f (Z u (basis i)) := by
    simpa only [entry_fixed i hs] using hsquare (Fin.castLE hs i)
  have recover {v w : V s} (hv : e (Z t v) = f (Z u w)) : v = w := by
    have hsame := map_Z_agree e.toMonoidHom f.toMonoidHom hfix v
    exact Z_injective u (f.injective (hsame.symm.trans hv))
  apply entry_injective
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [entry_upper hij, entry_upper hij]
  · exact recover (hsquare i)
  · apply recover
    rw [← gen_comm t i j hji, ← gen_comm u i j hji, map_commutatorElement, map_commutatorElement]
    exact BilinearExtension.lift_commutator_eq_of_base_eq (h i) (h j)

end Erdos1160Growth.SharpFamily

namespace Erdos1160Growth.SharpFamily

theorem triangular_card (d : ℕ) :
    Nat.card ((i : Fin d) × Fin i.val) = d * (d - 1) / 2 := by
  rw [Nat.card_sigma]
  simp only [Nat.card_fin]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) d).trans (Finset.sum_range_id d)

end Erdos1160Growth.SharpFamily

namespace Erdos1160Growth.SharpFamily

private instance {d s : ℕ} (t : Param d s) : Finite (G t) :=
  Finite.of_equiv _ (BilinearExtension.coordinateEquiv (form t)).symm

private def bundled {d s : ℕ} (t : Param d s) : FiniteGrp.{0} := FiniteGrp.of (G t)

private theorem bundled_order {d s : ℕ} (t : Param d s) : Nat.card (bundled t) = 2 ^ (d+s) := by
  change Nat.card (BilinearExtension (form t)) = _
  rw [BilinearExtension.card]
  simp only [V, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_add]

theorem parameter_card {d s : ℕ} (hs : s ≤ d) :
    Nat.card (Param d s) = 2 ^ (s * (d * (d - 1) / 2 + d - s)) := by
  change Nat.card (Slot d s → Fin s → ZMod 2) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul]
  unfold Slot
  rw [Nat.card_sum, triangular_card, Nat.card_fin]
  have h : d * (d - 1) / 2 + (d - s) = d * (d - 1) / 2 + d - s := by omega
  rw [h]


theorem sharp_parameter_lower {d s : ℕ} (hs : s ≤ d) :
    2 ^ (s * (d * (d - 1) / 2 + d - s)) ≤
      Erdos1160.g (2 ^ (d+s)) * 2 ^ (d*d) := by
  let code (a r : Param d s) (e : bundled a ≃* bundled r) (i : Fin d) : V d :=
    (e (gen a i) : G r).base
  have sep (a b r : Param d s) (e : bundled a ≃* bundled r) (f : bundled b ≃* bundled r)
      (h : code a r e = code b r f) : a = b :=
    recover_of_equal_base hs a b r e f (congrFun h)
  have h := Erdos1160.PresentationCount.card_le_of_relative_codes bundled bundled_order code sep
  rw [parameter_card hs] at h
  change _ ≤ _ * Nat.card (Fin d → Fin d → ZMod 2) at h
  simpa only [Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul] using h

end Erdos1160Growth.SharpFamily

namespace Erdos1160Growth.SharpFamily

private theorem converted_bound (m d s : ℕ) (hs : s ≤ d) (horder : d+s=m)
    (hexp : 2*m^3 + (d*d)*27 ≤ (s*(d*(d-1)/2+d-s))*27 + 12*m^2) :
    2^(2*m^3) ≤ Erdos1160.g (2^m)^27 * 2^(12*m^2) := by
  have count := Nat.pow_le_pow_left (sharp_parameter_lower hs) 27
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, horder] at count
  apply Nat.le_of_mul_le_mul_right (c := 2^((d*d)*27)) _ (Nat.pow_pos (by decide))
  calc
    2^(2*m^3) * 2^((d*d)*27) = 2^(2*m^3+(d*d)*27) := (pow_add _ _ _).symm
    _ ≤ 2^((s*(d*(d-1)/2+d-s))*27+12*m^2) := Nat.pow_le_pow_right (by decide) hexp
    _ = _ := pow_add _ _ _
    _ ≤ (Erdos1160.g (2^m)^27 * 2^((d*d)*27)) * 2^(12*m^2) :=
      Nat.mul_le_mul_right _ count
    _ = _ := Nat.mul_right_comm _ _ _

private theorem triangle_even (u : ℕ) :
    (2*u)*(2*u-1)/2 = u*(2*u-1) := by
  rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]

private theorem triangle_odd (u : ℕ) :
    (2*u+1)*(2*u+1-1)/2 = (2*u+1)*u := by
  have h : 2*u+1-1 = 2*u := by omega
  rw [h, show (2*u+1)*(2*u) = (2*u+1)*u*2 by ring, Nat.mul_div_cancel _ (by decide)]


theorem higman_lower_all (m : ℕ) (hm : 3 ≤ m) :
    2^(2*m^3) ≤ Erdos1160.g (2^m)^27 * 2^(12*m^2) := by
  let k := m/3-1
  have cases_m : m=3*(k+1) ∨ m=3*(k+1)+1 ∨ m=3*(k+1)+2 := by
    dsimp [k]
    omega
  have even_pred : 2*(k+1)-1 = 2*k+1 := by omega
  rcases cases_m with h | h | h
  · apply converted_bound m (2*(k+1)) (k+1) (by omega) (by omega)
    rw [h, triangle_even, even_pred]
    have sub_id : (k+1)*(2*k+1)+2*(k+1)-(k+1) = (k+1)*(2*k+1)+(k+1) := by omega
    rw [sub_id]
    exact le_of_eq (by ring)
  · apply converted_bound m (2*(k+1)) (k+2) (by omega) (by omega)
    rw [h, triangle_even, even_pred]
    have sub_id : (k+1)*(2*k+1)+2*(k+1)-(k+2) = (k+1)*(2*k+1)+k := by omega
    rw [sub_id]
    apply Nat.le.intro (k := 27*k+10)
    ring
  · apply converted_bound m (2*(k+1)+1) (k+2) (by omega) (by omega)
    rw [h, triangle_odd]
    have sub_id : (2*(k+1)+1)*(k+1)+(2*(k+1)+1)-(k+2) =
        (2*(k+1)+1)*(k+1)+(k+1) := by omega
    rw [sub_id]
    apply Nat.le.intro (k := 18*k+23)
    ring

end Erdos1160Growth.SharpFamily




open CategoryTheory

namespace OMA.Nil


def nilClasses (n : ℕ) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  Quotient.mk _ '' {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsNilpotent G}




theorem finite_groupStr (n : ℕ) : Finite (Group (Fin n)) :=
  Finite.of_injective
    (fun s : Group (Fin n) => @HMul.hMul (Fin n) (Fin n) (Fin n) (@instHMul _ s.toMul))
    (fun _ _ h => Group.ext h)


noncomputable def classOf (n : ℕ) (s : Group (Fin n)) :
    Quotient (isIsomorphicSetoid FiniteGrp.{0}) :=
  Quotient.mk _ (@FiniteGrp.of (Fin n) s inferInstance)

theorem image_subset (n : ℕ) :
    Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = n}
      ⊆ Set.range (classOf n) := by
  rintro _ ⟨G, hG, rfl⟩
  let e : Fin n ≃ G := ((Finite.equivFin G).trans (finCongr hG)).symm
  let s : Group (Fin n) := e.group
  refine ⟨s, Quotient.sound ⟨?_⟩⟩
  exact InducedCategory.isoMk (MulEquiv.toGrpIso (X := GrpCat.of (Fin n)) (Y := G.toGrp) e.mulEquiv)

theorem classes_finite (n : ℕ) :
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}).Finite :=
  have := finite_groupStr n
  (Set.finite_range (classOf n)).subset (image_subset n)

theorem mk_eq_iff (G H : FiniteGrp.{0}) :
    Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G = Quotient.mk _ H ↔ Nonempty (G ≃* H) := by
  constructor
  · intro h
    obtain ⟨i⟩ := Quotient.exact h
    exact ⟨Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso i)⟩
  · rintro ⟨e⟩
    exact Quotient.sound ⟨InducedCategory.isoMk (MulEquiv.toGrpIso (X := G.toGrp) (Y := H.toGrp) e)⟩

theorem nil_iso {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    [Group.IsNilpotent G] [Group.IsNilpotent H] (hc : Nat.card G = Nat.card H)
    (h : ∀ p : (Nat.card G).primeFactors, ∀ (P : Sylow p G) (Q : Sylow p H), Nonempty (P ≃* Q)) :
    Nonempty (G ≃* H) := by
  have eG := Sylow.directProductOfNormal (G := G) (fun _ => inferInstance)
  have eH := Sylow.directProductOfNormal (G := H) (fun _ => inferInstance)
  rw [← hc] at eH
  have key : ∀ p : (Nat.card G).primeFactors,
      Nonempty ((∀ P : Sylow p G, P) ≃* (∀ Q : Sylow p H, Q)) := by
    intro p
    have := Fact.mk (Nat.prime_of_mem_primeFactors p.2)
    let := Sylow.unique_of_normal (default : Sylow p G) inferInstance
    let := Sylow.unique_of_normal (default : Sylow p H) inferInstance
    have e1 := MulEquiv.piUnique (fun P : Sylow p G => ↥(P : Subgroup G))
    have e2 := MulEquiv.piUnique (fun Q : Sylow p H => ↥(Q : Subgroup H))
    exact ⟨e1.trans ((Classical.choice (h p _ _)).trans e2.symm)⟩
  have e := fun p => Classical.choice (key p)
  exact ⟨eG.symm.trans ((MulEquiv.piCongrRight e).trans eH)⟩


noncomputable def sylClass (q : Quotient (isIsomorphicSetoid FiniteGrp.{0})) (p : ℕ) :
    Quotient (isIsomorphicSetoid FiniteGrp.{0}) :=
  Quotient.mk _ (FiniteGrp.of (default : Sylow p q.out))

theorem out_props {n : ℕ} {q : Quotient (isIsomorphicSetoid FiniteGrp.{0})}
    (hq : q ∈ nilClasses n) : Nat.card q.out = n ∧ Group.IsNilpotent q.out := by
  obtain ⟨G, ⟨hG, hN⟩, rfl⟩ := hq
  obtain ⟨e⟩ := (mk_eq_iff _ _).1 (Quotient.out_eq (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G))
  exact ⟨(Nat.card_congr e.toEquiv).trans hG, Group.nilpotent_of_mulEquiv e.symm⟩

theorem nil_le_prod (n : ℕ) (hn : 0 < n) :
    (nilClasses n).ncard ≤ ∏ p ∈ n.primeFactors, Erdos1160.g (p ^ n.factorization p) := by
  classical
  let T : n.primeFactors → Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) := fun p =>
    Quotient.mk _ '' {G : FiniteGrp.{0} | Nat.card G = p.1 ^ n.factorization p.1}
  let f : Quotient (isIsomorphicSetoid FiniteGrp.{0}) →
      (n.primeFactors → Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
    fun q p => sylClass q p.1
  have hfin : (Set.univ.pi T).Finite := Set.Finite.pi fun p => classes_finite _
  have hle : (nilClasses n).ncard ≤ (Set.univ.pi T).ncard := by
    refine Set.ncard_le_ncard_of_injOn f ?_ ?_ hfin
    · intro q hq p _
      obtain ⟨hc, _⟩ := out_props hq
      have := Fact.mk (Nat.prime_of_mem_primeFactors p.2)
      refine ⟨_, ?_, rfl⟩
      show Nat.card (default : Sylow p.1 q.out) = _
      rw [Sylow.card_eq_multiplicity, hc]
    · intro q₁ hq₁ q₂ hq₂ hf
      obtain ⟨hc₁, hN₁⟩ := out_props hq₁
      obtain ⟨hc₂, hN₂⟩ := out_props hq₂
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, mk_eq_iff]
      refine nil_iso (hc₁.trans hc₂.symm) ?_
      intro p P Q
      have hp : p.1 ∈ n.primeFactors := hc₁ ▸ p.2
      have := Fact.mk (Nat.prime_of_mem_primeFactors hp)
      let := Sylow.unique_of_normal (default : Sylow p q₁.out) inferInstance
      let := Sylow.unique_of_normal (default : Sylow p q₂.out) inferInstance
      have h1 := congrFun hf ⟨p.1, hp⟩
      obtain ⟨e⟩ := (mk_eq_iff _ _).1 h1
      rw [Subsingleton.elim P default, Subsingleton.elim Q default]
      exact ⟨e⟩
  refine hle.trans (le_of_eq ?_)
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.Set.univPi T), Nat.card_pi]
  rw [← Finset.prod_coe_sort n.primeFactors]
  rfl



theorem g_pow_six_le (p a : ℕ) (hp : p.Prime) : Erdos1160.g (p ^ a) ^ 6 ≤ p ^ (a ^ 3) := by
  haveI : Fact p.Prime := ⟨hp⟩
  calc Erdos1160.g (p ^ a) ^ 6 ≤ (p ^ (a.choose 2 + a.choose 3)) ^ 6 :=
        Nat.pow_le_pow_left (OMA.PC.g_le p a) 6
    _ = p ^ (6 * (a.choose 2 + a.choose 3)) := by rw [← pow_mul, mul_comm]
    _ ≤ p ^ (a ^ 3) :=
        Nat.pow_le_pow_right hp.pos (by have := OMA.PC.choose_arith a; omega)

theorem higman (m : ℕ) (hm : 3 ≤ m) :
    2 ^ (2 * m ^ 3) ≤ Erdos1160.g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2) :=
  Erdos1160Growth.SharpFamily.higman_lower_all m hm



lemma h1_two (b : ℕ) : Erdos1160.g (2 ^ b) ^ 2166 ≤ 2 ^ (361 * b ^ 3) := by
  calc Erdos1160.g (2 ^ b) ^ 2166 = (Erdos1160.g (2 ^ b) ^ 6) ^ 361 := by rw [← pow_mul]
    _ ≤ (2 ^ (b ^ 3)) ^ 361 := Nat.pow_le_pow_left (g_pow_six_le 2 b Nat.prime_two) 361
    _ = 2 ^ (361 * b ^ 3) := by rw [← pow_mul, mul_comm]

lemma h1_odd (p a c : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p ^ a < 2 ^ c) :
    Erdos1160.g (p ^ a) ^ 2166 ≤ (p ^ a) ^ (144 * c ^ 2) := by
  have hsq : 361 * a ^ 2 ≤ 144 * c ^ 2 := by
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have h1 : 2 ^ (19 * a) < 2 ^ (12 * c) := by
      calc 2 ^ (19 * a) = (2 ^ 19) ^ a := by rw [pow_mul]
        _ ≤ (3 ^ 12) ^ a := Nat.pow_le_pow_left (by norm_num) a
        _ = (3 ^ a) ^ 12 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (p ^ a) ^ 12 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hp3 a) 12
        _ < (2 ^ c) ^ 12 := Nat.pow_lt_pow_left hlt (by norm_num)
        _ = 2 ^ (12 * c) := by rw [← pow_mul, mul_comm]
    have h3 : 19 * a < 12 * c := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h1
    nlinarith
  have hp1 : 1 ≤ p := hp.one_lt.le
  calc Erdos1160.g (p ^ a) ^ 2166 = (Erdos1160.g (p ^ a) ^ 6) ^ 361 := by rw [← pow_mul]
    _ ≤ (p ^ (a ^ 3)) ^ 361 := Nat.pow_le_pow_left (g_pow_six_le p a hp) 361
    _ = p ^ (a * (361 * a ^ 2)) := by rw [← pow_mul]; ring_nf
    _ ≤ p ^ (a * (144 * c ^ 2)) := Nat.pow_le_pow_right hp1 (Nat.mul_le_mul_left a hsq)
    _ = (p ^ a) ^ (144 * c ^ 2) := by rw [pow_mul]

lemma h1_cubic (b c : ℕ) (h : b ≤ 3 * c) :
    64 * (361 * b ^ 3 + c * (144 * c ^ 2)) ≤ 9891 * (b + c) ^ 3 := by
  nlinarith [Nat.mul_le_mul_right (13213 * b ^ 2 + 9966 * b * c + 225 * c ^ 2) h]

lemma h1_arith (K X : ℕ) (hK : 1000 ≤ K) (hX : 64 * X ≤ 9891 * (K + 2) ^ 3) :
    X * 27 + 12 * K ^ 2 * 2166 ≤ 2 * K ^ 3 * 2166 := by
  have h1 : 1000 * K ≤ K ^ 2 := by nlinarith
  have h2 : 1000 * K ^ 2 ≤ K ^ 3 := by nlinarith
  nlinarith

theorem target2 : ∀ᶠ m : ℕ in Filter.atTop, ∀ n ∈ Finset.Ico 1 (2 ^ m),
    (¬ ∃ k : ℕ, n = 2 ^ k) → 7 * m < 11 * n.factorization 2 → 4 * n.factorization 2 ≤ 3 * m →
    (nilClasses n).ncard ≤ 2 ^ (m - 2) * Erdos1160.g (2 ^ (m - 2)) := by
  filter_upwards [Filter.eventually_ge_atTop 1002] with m hm n hn _hpow h7 h4
  rw [Finset.mem_Ico] at hn
  have hn0 : n ≠ 0 := by omega
  obtain ⟨b, hb⟩ : ∃ b, n.factorization 2 = b := ⟨_, rfl⟩
  rw [hb] at h7 h4
  obtain ⟨c, hc⟩ : ∃ c, m = b + c := ⟨m - b, by omega⟩
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hn0⟩
    exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn0).2 (by omega)
  have hfac := Nat.prod_factorization_pow_eq_self hn0
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  obtain ⟨q, hq⟩ : ∃ q, ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p = q := ⟨_, rfl⟩
  have hnq : 2 ^ b * q = n := by
    rw [← hfac, ← hq, ← hb]
    exact Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h] at hnq; omega
    · exact h
  have hqc : q < 2 ^ c := by
    have : 2 ^ b * q < 2 ^ b * 2 ^ c := by rw [hnq, ← pow_add, ← hc]; exact hn.2
    exact Nat.lt_of_mul_lt_mul_left this
  set N := (nilClasses n).ncard
  have hN : N ^ 2166 ≤ 2 ^ (361 * b ^ 3 + c * (144 * c ^ 2)) := by
    calc N ^ 2166 ≤ (∏ p ∈ n.primeFactors, Erdos1160.g (p ^ n.factorization p)) ^ 2166 :=
          Nat.pow_le_pow_left (nil_le_prod n (by omega)) _
      _ = ∏ p ∈ n.primeFactors, Erdos1160.g (p ^ n.factorization p) ^ 2166 :=
          (Finset.prod_pow _ _ _).symm
      _ = Erdos1160.g (2 ^ n.factorization 2) ^ 2166 *
            ∏ p ∈ n.primeFactors.erase 2, Erdos1160.g (p ^ n.factorization p) ^ 2166 :=
          (Finset.mul_prod_erase n.primeFactors
            (fun p => Erdos1160.g (p ^ n.factorization p) ^ 2166) h2mem).symm
      _ ≤ 2 ^ (361 * b ^ 3) *
            ∏ p ∈ n.primeFactors.erase 2, (p ^ n.factorization p) ^ (144 * c ^ 2) := by
          apply Nat.mul_le_mul
          · rw [hb]; exact h1_two b
          · apply Finset.prod_le_prod'
            intro p hp
            have hp2 := Finset.ne_of_mem_erase hp
            have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
            apply h1_odd p _ c hpp hp2
            have hdvd : p ^ n.factorization p ∣ q := by
              rw [← hq]
              exact Finset.dvd_prod_of_mem (fun p => p ^ n.factorization p) hp
            exact lt_of_le_of_lt (Nat.le_of_dvd hq0 hdvd) hqc
      _ = 2 ^ (361 * b ^ 3) * q ^ (144 * c ^ 2) := by rw [Finset.prod_pow, hq]
      _ ≤ 2 ^ (361 * b ^ 3) * (2 ^ c) ^ (144 * c ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqc.le _)
      _ = 2 ^ (361 * b ^ 3 + c * (144 * c ^ 2)) := by rw [← pow_mul, ← pow_add]
  obtain ⟨K, hK⟩ : ∃ K, m = K + 2 := ⟨m - 2, by omega⟩
  have hK2 : m - 2 = K := by omega
  rw [hK2]
  set G := Erdos1160.g (2 ^ K)
  have hX := h1_cubic b c (by omega)
  have hbc : b + c = K + 2 := by omega
  rw [hbc] at hX
  have hA := h1_arith K _ (by omega) hX
  have hH := higman K (by omega)
  have hH' : 2 ^ (2 * K ^ 3 * 2166) ≤ G ^ 58482 * 2 ^ (12 * K ^ 2 * 2166) := by
    calc 2 ^ (2 * K ^ 3 * 2166) = (2 ^ (2 * K ^ 3)) ^ 2166 := by rw [pow_mul]
      _ ≤ (G ^ 27 * 2 ^ (12 * K ^ 2)) ^ 2166 := Nat.pow_le_pow_left hH _
      _ = G ^ (27 * 2166) * 2 ^ (12 * K ^ 2 * 2166) := by rw [mul_pow, ← pow_mul, ← pow_mul]
  have hC : N ^ 58482 * 2 ^ (12 * K ^ 2 * 2166) ≤ G ^ 58482 * 2 ^ (12 * K ^ 2 * 2166) := by
    calc N ^ 58482 * 2 ^ (12 * K ^ 2 * 2166)
          = (N ^ 2166) ^ 27 * 2 ^ (12 * K ^ 2 * 2166) := by rw [← pow_mul]
      _ ≤ (2 ^ (361 * b ^ 3 + c * (144 * c ^ 2))) ^ 27 * 2 ^ (12 * K ^ 2 * 2166) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN _)
      _ = 2 ^ ((361 * b ^ 3 + c * (144 * c ^ 2)) * 27 + 12 * K ^ 2 * 2166) := by
          rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (2 * K ^ 3 * 2166) := Nat.pow_le_pow_right (by norm_num) hA
      _ ≤ _ := hH'
  have hD := Nat.le_of_mul_le_mul_right hC (by positivity)
  have hNG : N ≤ G := (Nat.pow_le_pow_iff_left (by norm_num)).1 hD
  exact le_trans hNG (Nat.le_mul_of_pos_left _ (by positivity))

end OMA.Nil

theorem child1_solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H2_R1.H1 :=
  OMA.Nil.target2

end Child1

namespace Child2


section



namespace Erdos1160.Tables

open CategoryTheory


def orderClasses (n : ℕ) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  Quotient.mk _ '' {G : FiniteGrp.{0} | Nat.card G = n}


def GroupTable (n : ℕ) :=
  { t : Fin n → Fin n → Fin n // ∃ s : Group (Fin n), s.mul = t }

instance {n : ℕ} : Finite (GroupTable n) := by
  unfold GroupTable
  infer_instance


noncomputable abbrev model {n : ℕ} (t : GroupTable n) : FiniteGrp.{0} :=
  @FiniteGrp.of (Fin n) t.property.choose inferInstance


def product (G : FiniteGrp) (a b : G) : G := a * b

theorem model_mul {n : ℕ} (t : GroupTable n) (a b : Fin n) :
    product (model t) a b = t.val a b :=
  congrFun (congrFun t.property.choose_spec a) b


noncomputable def groupClass {n : ℕ} (t : GroupTable n) :
    Quotient (isIsomorphicSetoid FiniteGrp.{0}) :=
  Quotient.mk _ (model t)


theorem iso_of_mul_equiv {G H : FiniteGrp} (e : G ≃ H)
    (h : ∀ a b, e (product G a b) = product H (e a) (e b)) : Nonempty (G ≅ H) := by
  let f : G ≃* H := { e with map_mul' := h }
  exact ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) f.toGrpIso⟩


theorem range_groupClass (n : ℕ) : Set.range (@groupClass n) = orderClasses n := by
  ext c
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨model t, Nat.card_fin n, rfl⟩
  · rintro ⟨G, hG, rfl⟩
    let e : Fin n ≃ G := ((Nat.equivFinOfCardPos (α := G) Nat.card_pos.ne').trans
      (finCongr hG)).symm
    let law : Group (Fin n) := e.group
    let t : GroupTable n := ⟨law.mul, law, rfl⟩
    refine ⟨t, Quotient.sound ?_⟩
    apply iso_of_mul_equiv e
    intro a b
    exact (congrArg (fun z => e z) (model_mul t a b)).trans (e.apply_symm_apply (e a * e b))

theorem orderClasses_finite (n : ℕ) : (orderClasses n).Finite := by
  rw [← range_groupClass]
  exact Set.finite_range _

theorem g_pos {n : ℕ} (hn : 0 < n) : 0 < Erdos1160.g n := by
  let : NeZero n := ⟨hn.ne'⟩
  let G := @FiniteGrp.of (Multiplicative (Fin n)) inferInstance (inferInstanceAs (Finite (Fin n)))
  change 0 < (orderClasses n).ncard
  exact ((Set.ncard_pos (orderClasses_finite n)).2
    ⟨Quotient.mk _ G, G, Nat.card_fin n, rfl⟩)

end Erdos1160.Tables

end


section

namespace Erdos1160.DirectFactors

open Function


theorem idempotent_power {M : Type*} [Monoid M] [Finite M] (x : M) :
    ∃ n : ℕ, 0 < n ∧ x^(n+n) = x^n := by
  obtain ⟨i,j,hij,he⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => x^k) (fun _ => Set.mem_univ _)
  let d := j-i
  have hd : 0 < d := by dsimp [d]; omega
  have hp : x^i * x^d = x^i := by
    rw [← pow_add, show i+d=j by dsimp [d]; omega]
    exact he.symm
  have periodic (k : ℕ) : x^i * x^(d*k) = x^i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, pow_add, ← mul_assoc, ih, hp]
  let n := d*(i+1)
  have hi : i ≤ n := by
    dsimp [n]
    have := Nat.mul_le_mul_right (i+1) hd
    omega
  refine ⟨n, Nat.mul_pos hd (Nat.succ_pos _), ?_⟩
  calc
    x^(n+n) = x^(n-i) * (x^i * x^n) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi, ← pow_add]
    _ = x^n := by rw [show x^i*x^n=x^i from periodic (i+1), ← pow_add, Nat.sub_add_cancel hi]


def Indecomp (A : Type) [Group A] : Prop :=
  ∀ (B C : Type) [Group B] [Group C] [Finite B] [Finite C],
    (A ≃* B × C) → Subsingleton B ∨ Subsingleton C

private def multiply {A B C : Type*} [Group A] [Group B] [Group C]
    (u : A →* C) (v : B →* C) (h : ∀ a b, Commute (u a) (v b)) : A × B →* C where
  toFun x := u x.1 * v x.2
  map_one' := by simp
  map_mul' x y := by
    change u (x.1*y.1) * v (x.2*y.2) = (u x.1*v x.2)*(u y.1*v y.2)
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (u y.1), (h y.1 x.2).eq]
    simp only [mul_assoc]

private theorem bijective_split {A B : Type*} [Group A] [Group B]
    (p : A →* B) (s : B →* A) (hs : ∀ b, p (s b) = b)
    (hc : ∀ b (k : p.ker), Commute (s b) k.val) :
    Bijective (multiply s p.ker.subtype hc) := by
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    rintro ⟨b,k⟩ hk
    change s b * k.val = 1 at hk
    have hb := congrArg p hk
    rw [map_mul, hs, k.property, mul_one, map_one] at hb
    subst b
    simpa using hk
  · intro a
    refine ⟨⟨p a, ⟨(s (p a))⁻¹*a, ?_⟩⟩, ?_⟩
    · change p ((s (p a))⁻¹*a) = 1
      simp [hs]
    · change s (p a) * ((s (p a))⁻¹ * a) = a
      simp

private def normalMap {A : Type} [Group A] (f : Monoid.End A) : Prop :=
  ∀ a x, f (a*x*a⁻¹) = a*f x*a⁻¹

private theorem normal_pow {A : Type} [Group A] {f : Monoid.End A}
    (hf : normalMap f) (n : ℕ) : normalMap (f^n) := by
  induction n with
  | zero => intro a x; rfl
  | succ n ih =>
    intro a x
    rw [pow_succ]
    change (f^n) (f (a*x*a⁻¹)) = a * (f^n) (f x) * a⁻¹
    rw [hf, ih]


private theorem normal_dichotomy {A : Type} [Group A] [Finite A]
    (hA : Indecomp A) (f : Monoid.End A) (hf : normalMap f) :
    Bijective f ∨ ∃ n : ℕ, 0 < n ∧ ∀ x, (f^n) x = 1 := by
  classical
  letI : Finite (Monoid.End A) := Finite.of_injective _ (DFunLike.coe_injective :
    Injective (fun z : Monoid.End A => (z : A → A)))
  obtain ⟨n,hn,hh⟩ := idempotent_power f
  let e := f^n
  have idem (x : A) : e (e x) = e x := by
    rw [pow_add] at hh
    exact DFunLike.congr_fun hh x
  let p := e.rangeRestrict
  let s := e.range.subtype
  have hs (b : e.range) : p (s b) = b := by
    apply Subtype.ext
    obtain ⟨x,hx⟩ := b.property
    change e b.val = b.val
    rw [← hx]
    exact idem x
  have hc (b : e.range) (k : p.ker) : Commute (s b) k.val := by
    obtain ⟨x,hx⟩ := b.property
    have hk : e k.val = 1 := congrArg Subtype.val k.property
    have h := normal_pow hf n k.val x
    change e (k.val*x*k.val⁻¹) = k.val*e x*k.val⁻¹ at h
    rw [map_mul, map_mul, map_inv, hk, one_mul, inv_one, mul_one] at h
    change b.val * k.val = k.val * b.val
    rw [← hx]
    exact (eq_mul_inv_iff_mul_eq.mp h)
  let iso := MulEquiv.ofBijective _ (bijective_split p s hs hc)
  rcases hA _ _ iso.symm with h | h
  · right
    exact ⟨n,hn,fun x => congrArg Subtype.val (@Subsingleton.elim _ h (p x) 1)⟩
  · left
    have he : Injective p := (injective_iff_map_eq_one _).mpr fun x hx =>
      congrArg Subtype.val (@Subsingleton.elim _ h (⟨x,hx⟩ : p.ker) 1)
    apply (Finite.injective_iff_bijective).mp
    intro x y hxy
    apply he
    apply Subtype.ext
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    change (f^n) x = (f^n) y
    rw [hk,pow_succ]
    exact congrArg (f^k) hxy

section Exchange

variable {A B H K : Type} [Group A] [Group B] [Group H] [Group K]

private def leftIn (e : A × B ≃* H × K) : A →* H :=
  (MonoidHom.fst H K).comp (e.toMonoidHom.comp (MonoidHom.inl A B))

private def leftOut (e : A × B ≃* H × K) : H →* A := leftIn e.symm

private def component (e : A × B ≃* H × K) : Monoid.End A := (leftOut e).comp (leftIn e)

private theorem component_normal (e : A × B ≃* H × K) : normalMap (component e) := by
  intro a x
  let u := e (a,1)
  let v := e (x,1)
  have conj : e (a*x*a⁻¹,1) = u*v*u⁻¹ := by
    change e (a*x*a⁻¹,1) = e (a,1)*e (x,1)*(e (a,1))⁻¹
    rw [←map_inv, ←map_mul, ←map_mul]
    simp
  have proj : ((u*v*u⁻¹).1, (1:K)) = u * (v.1,1) * u⁻¹ := by ext <;> simp
  change (e.symm ((e (a*x*a⁻¹,1)).1,1)).1 = a*(e.symm (v.1,1)).1*a⁻¹
  rw [conj, proj, map_mul, map_mul, map_inv]
  simp [u]

private theorem component_choice [Finite A] (ha : Indecomp A)
    (e : A × B ≃* H × K) :
    Bijective (component e) ∨ Bijective (component (e.trans (MulEquiv.prodComm (M:=H) (N:=K)))) := by
  let f := component e
  let g := component (e.trans (MulEquiv.prodComm (M:=H) (N:=K)))
  have split (x : A) : f x * g x = x := by
    change (e.symm ((e (x,1)).1,1)).1 * (e.symm (1,(e (x,1)).2)).1 = x
    rw [← Prod.fst_mul, ← map_mul]
    simp
  rcases normal_dichotomy ha f (component_normal e) with h | ⟨n,hn,h⟩
  · exact Or.inl h
  · right
    apply Finite.injective_iff_bijective.mp
    apply (injective_iff_map_eq_one _).mpr
    intro x hx
    have fix : f x = x := by simpa only [show g x = 1 from hx,mul_one] using split x
    have iter (k : ℕ) : (f^k) x = x := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ]
        change (f^k) (f x) = x
        rw [fix, ih]
    exact (iter n).symm.trans (h x)


private theorem exchange_left (e : A × B ≃* H × K) (hf : Bijective (component e)) :
    ∃ (T : Subgroup H), Nonempty (H ≃* A × T) ∧ Nonempty (B ≃* T × K) := by
  let p := leftOut e
  let i := leftIn e
  let f := MulEquiv.ofBijective (component e) hf
  let s := i.comp f.symm.toMonoidHom
  have hs (a : A) : p (s a) = a := f.apply_symm_apply a
  have hc (a : A) (k : p.ker) : Commute (s a) k.val := by
    have hk : (e.symm (k.val,1)).1 = 1 := k.property
    have cs : Commute (f.symm a,(1:B)) (e.symm (k.val,1)) := by
      change (_,_) * _ = _ * (_,_)
      ext <;> simp [hk]
    have hc' := (cs.map e.toMonoidHom).map (MonoidHom.fst H K)
    simpa [s, i, leftIn] using hc'
  refine ⟨p.ker, ⟨(MulEquiv.ofBijective _ (bijective_split p s hs hc)).symm⟩, ?_⟩
  let w : p.ker × K →* B := (MonoidHom.snd A B).comp
    (e.symm.toMonoidHom.comp (p.ker.subtype.prodMap (MonoidHom.id K)))
  have inj : Injective w := by
    apply (injective_iff_map_eq_one _).mpr
    rintro ⟨h,k⟩ hk
    change (e.symm (h.val,k)).2 = 1 at hk
    let a := (e.symm (h.val,k)).1
    have ea : e (a,1) = (h.val,k) := by
      apply e.symm.injective
      rw [e.symm_apply_apply]
      exact Prod.ext rfl hk.symm
    have fa : f a = 1 := by
      change p (e (a,1)).1 = 1
      rw [ea]
      exact h.property
    have ha : a = 1 := f.injective (fa.trans f.map_one.symm)
    rw [ha, show ((1,1) : A × B) = 1 from rfl, map_one] at ea
    exact Prod.ext (Subtype.ext (congrArg Prod.fst ea.symm)) (congrArg (Prod.snd (α:=H)) ea.symm)
  have sur : Surjective w := by
    intro b
    let v := e (1,b)
    let a := f.symm (p v.1)
    let z := e (a,1)
    have hz : p z.1 = p v.1 := f.apply_symm_apply _
    refine ⟨⟨⟨(z⁻¹*v).1, ?_⟩,(z⁻¹*v).2⟩, ?_⟩
    · change p (z.1⁻¹*v.1) = 1
      simp [hz]
    · change (e.symm (z⁻¹*v)).2 = b
      simp [z,v]
  exact ⟨(MulEquiv.ofBijective w ⟨inj,sur⟩).symm⟩


theorem exchange [Finite A] (ha : Indecomp A) (e : A × B ≃* H × K) :
    (∃ T : Subgroup H, Nonempty (H ≃* A × T) ∧ Nonempty (B ≃* T × K)) ∨
    (∃ T : Subgroup K, Nonempty (K ≃* A × T) ∧ Nonempty (B ≃* H × T)) := by
  rcases component_choice ha e with l | r
  · exact Or.inl (exchange_left e l)
  · obtain ⟨T,h,⟨b⟩⟩ := exchange_left (e.trans (MulEquiv.prodComm (M:=H) (N:=K))) r
    exact Or.inr ⟨T,h,⟨b.trans MulEquiv.prodComm⟩⟩

end Exchange

open CategoryTheory Tables

abbrev Class := Quotient (isIsomorphicSetoid FiniteGrp.{0})
private abbrev cl (A : FiniteGrp.{0}) : Class := Quotient.mk _ A
private abbrev prodGrp (A B : FiniteGrp.{0}) := FiniteGrp.of (A × B)

private theorem cl_congr {A B : FiniteGrp.{0}} (e : A ≃* B) : cl A = cl B :=
  Quotient.sound ⟨InducedCategory.isoMk (F:=FiniteGrp.toGrp) e.toGrpIso⟩

private noncomputable def equivOfEq {A B : FiniteGrp.{0}} (h : cl A = cl B) : A ≃* B :=
  ((inducedFunctor FiniteGrp.toGrp).mapIso (Quotient.exact h).some).groupIsoToMulEquiv

private def attach (A : FiniteGrp.{0}) : Class → Class :=
  Quotient.map (prodGrp A) (by
    rintro B C ⟨e⟩
    apply Quotient.exact
    exact cl_congr ((MulEquiv.refl A).prodCongr
      ((inducedFunctor FiniteGrp.toGrp).mapIso e).groupIsoToMulEquiv))


def pairs (G : FiniteGrp.{0}) : Set (Class × Class) :=
  {p | ∃ H K : FiniteGrp.{0}, p = (cl H,cl K) ∧ Nonempty (G ≃* H × K)}

private theorem cover {G A B : FiniteGrp.{0}} (e : G ≃* A × B) (ha : Indecomp A) :
    pairs G ⊆ (fun p : Class × Class => (attach A p.1,p.2)) '' pairs B ∪
      (fun p : Class × Class => (p.1,attach A p.2)) '' pairs B := by
  rintro _ ⟨H,K,rfl,⟨v⟩⟩
  rcases exchange ha (e.symm.trans v) with ⟨T,⟨h⟩,⟨b⟩⟩ | ⟨T,⟨h⟩,⟨b⟩⟩
  · let F := FiniteGrp.of T
    exact Or.inl ⟨(cl F,cl K),⟨F,K,rfl,⟨b⟩⟩,Prod.ext (cl_congr h.symm) rfl⟩
  · let F := FiniteGrp.of T
    exact Or.inr ⟨(cl H,cl F),⟨H,F,rfl,⟨b⟩⟩,Prod.ext rfl (cl_congr h.symm)⟩

private theorem atom (G : FiniteGrp.{0}) (hg : 1 < Nat.card G) :
    ∃ A B : FiniteGrp.{0}, Indecomp A ∧ 1 < Nat.card A ∧ Nonempty (G ≃* A × B) := by
  classical
  by_cases h : Indecomp G
  · let e : G × PUnit ≃* G := MulEquiv.prodUnique
    exact ⟨G,FiniteGrp.of PUnit,h,hg,⟨e.symm⟩⟩
  · unfold Indecomp at h
    push Not at h
    obtain ⟨X,Y,gx,gy,fx,fy,e,nx,ny⟩ := h
    let _ := gx
    let _ := gy
    let _ := fx
    let _ := fy
    have hx : 1 < Nat.card X := by
      have hn : Nat.card X ≠ 1 := fun h => not_subsingleton X (Nat.card_eq_one_iff_unique.mp h).1
      have := Nat.card_pos (α:=X)
      omega
    have hy : 1 < Nat.card Y := by
      have hn : Nat.card Y ≠ 1 := fun h => not_subsingleton Y (Nat.card_eq_one_iff_unique.mp h).1
      have := Nat.card_pos (α:=Y)
      omega
    have hc : Nat.card G = Nat.card X * Nat.card Y :=
      (Nat.card_congr e.toEquiv).trans (Nat.card_prod _ _)
    obtain ⟨A,B,ha,hcard,⟨u⟩⟩ := atom (FiniteGrp.of X) hx
    exact ⟨A,prodGrp B (FiniteGrp.of Y),ha,hcard,
      ⟨(e.trans (u.prodCongr (MulEquiv.refl Y))).trans MulEquiv.prodAssoc⟩⟩
termination_by Nat.card G
decreasing_by change Nat.card X < Nat.card G; rw [hc]; nlinarith

private theorem trivialClass {G : FiniteGrp.{0}} (h : Nat.card G = 1) :
    cl G = cl (FiniteGrp.of PUnit) := by
  haveI := (Nat.card_eq_one_iff_unique.mp h).1
  letI : Unique G := uniqueOfSubsingleton 1
  let e : G ≃ PUnit := Equiv.ofUnique G PUnit
  exact cl_congr (B:=FiniteGrp.of PUnit) { e with map_mul' := fun _ _ => rfl }


theorem pairs_count (G : FiniteGrp.{0}) :
    (pairs G).Finite ∧ (pairs G).ncard ≤ Nat.card G := by
  classical
  by_cases hg : 1 < Nat.card G
  · obtain ⟨A,B,ha,hA,⟨e⟩⟩ := atom G hg
    have hc : Nat.card G = Nat.card A * Nat.card B :=
      (Nat.card_congr e.toEquiv).trans (Nat.card_prod _ _)
    obtain ⟨fin,cnt⟩ := pairs_count B
    have ff := (fin.image (fun p : Class × Class => (attach A p.1,p.2))).union
      (fin.image (fun p : Class × Class => (p.1,attach A p.2)))
    refine ⟨ff.subset (cover e ha), ?_⟩
    apply (Set.ncard_le_ncard (cover e ha) ff).trans
    apply (Set.ncard_union_le _ _).trans
    have hh := Nat.add_le_add (Set.ncard_image_le (s:=pairs B)
      (f:=fun p => (attach A p.1,p.2)) fin) (Set.ncard_image_le (s:=pairs B)
      (f:=fun p => (p.1,attach A p.2)) fin)
    exact hh.trans (by rw [hc]; nlinarith)
  · have pos : 0 < Nat.card G := Nat.card_pos
    let t := cl (FiniteGrp.of PUnit)
    have sub : pairs G ⊆ ({(t,t)} : Set (Class × Class)) := by
      rintro _ ⟨H,K,rfl,⟨v⟩⟩
      have h : Nat.card G = Nat.card H * Nat.card K :=
        (Nat.card_congr v.toEquiv).trans (Nat.card_prod _ _)
      have eq : Nat.card H * Nat.card K = 1 := by omega
      have hH := Nat.eq_one_of_mul_eq_one_right eq
      have hK : Nat.card K = 1 := by simpa [hH] using eq
      exact Prod.ext (trivialClass hH) (trivialClass hK)
    exact ⟨(Set.finite_singleton _).subset sub,
      (Set.ncard_le_ncard sub (Set.finite_singleton _)).trans (by simp; omega)⟩
termination_by Nat.card G
decreasing_by rw [hc]; have := Nat.card_pos (α:=B); nlinarith



theorem product_count (a b : ℕ) : g a * g b ≤ (a*b) * g (a*b) := by
  classical
  let F := (orderClasses_finite (a*b)).toFinset
  let S (c : Class) := pairs c.out
  have mem (c : Class) : c ∈ F ↔ c ∈ orderClasses (a*b) := Set.Finite.mem_toFinset _
  have sub : orderClasses a ×ˢ orderClasses b ⊆ ⋃ c ∈ F, S c := by
    rintro ⟨x,y⟩ ⟨⟨H,hH,rfl⟩,⟨K,hK,rfl⟩⟩
    let G := prodGrp H K
    have card : Nat.card G = a*b := (Nat.card_prod H K).trans (congrArg₂ (·*·) hH hK)
    refine Set.mem_iUnion.mpr ⟨cl G,Set.mem_iUnion.mpr ⟨(mem _).mpr ⟨G,card,rfl⟩, ?_⟩⟩
    exact ⟨H,K,rfl,⟨equivOfEq (Quotient.out_eq (cl G))⟩⟩
  have fin : (⋃ c ∈ F, S c).Finite :=
    F.finite_toSet.biUnion (fun c _ => (pairs_count c.out).1)
  have H : ∀ c ∈ F, (S c).ncard ≤ a*b := by
    intro c hc
    obtain ⟨G,hG,e⟩ := (mem c).mp hc
    have h := Nat.card_congr (equivOfEq (c.out_eq.trans e.symm)).toEquiv
    exact (pairs_count c.out).2.trans (h.trans hG).le
  calc
    g a * g b = (orderClasses a ×ˢ orderClasses b).ncard := Set.ncard_prod.symm
    _ ≤ _ := Set.ncard_le_ncard sub fin
    _ ≤ ∑ c ∈ F, (S c).ncard := F.set_ncard_biUnion_le S
    _ ≤ ∑ _c ∈ F, a*b := Finset.sum_le_sum H
    _ = (a*b)*g (a*b) := by
      have hf : F.card = g (a*b) := (Set.ncard_eq_toFinset_card _ (orderClasses_finite (a*b))).symm
      simp [hf,Nat.mul_comm]


end Erdos1160.DirectFactors

end


section



open CategoryTheory
open scoped BigOperators

namespace Erdos1160.NilpotentCounts
open Erdos1160.Tables


abbrev Profile (n : ℕ) := ∀ p : n.primeFactors, orderClasses (p.val ^ n.factorization p.val)

def nilpotentClasses (n : ℕ) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  Quotient.mk _ '' {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsNilpotent G}

noncomputable def rep {k : ℕ} (c : orderClasses k) : FiniteGrp.{0} :=
  Classical.choose c.property

theorem rep_class {k : ℕ} (c : orderClasses k) :
    Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (rep c) = c.val :=
  (Classical.choose_spec c.property).2

noncomputable def realize {n : ℕ} (x : Profile n) : FiniteGrp.{0} :=
  FiniteGrp.of (∀ p, rep (x p))

noncomputable def realizeClass {n : ℕ} (x : Profile n) :
    Quotient (isIsomorphicSetoid FiniteGrp.{0}) := Quotient.mk _ (realize x)

noncomputable def sylowProfile (G : FiniteGrp.{0}) : Profile (Nat.card G) := by
  intro p
  letI : Fact (Nat.Prime p.val) := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  let P : Sylow p.val G := default
  exact ⟨Quotient.mk _ (FiniteGrp.of P), FiniteGrp.of P, P.card_eq_multiplicity, rfl⟩

theorem realize_sylowProfile (G : FiniteGrp.{0}) [Group.IsNilpotent G] :
    realizeClass (sylowProfile G) = Quotient.mk _ G := by
  apply Quotient.sound
  let E : (∀ p : (Nat.card G).primeFactors,
      ∀ P : Sylow p.val G, P) ≃* G := Sylow.directProductOfNormal fun _ => inferInstance
  let L (p : (Nat.card G).primeFactors) :
      (∀ P : Sylow p.val G, P) ≃* rep (sylowProfile G p) := by
    letI : Fact (Nat.Prime p.val) := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    let P : Sylow p.val G := default
    have h : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (rep (sylowProfile G p)) =
        Quotient.mk _ (FiniteGrp.of P) := rep_class _
    let i := Classical.choice (Quotient.exact h)
    let e := ((inducedFunctor FiniteGrp.toGrp).mapIso i).groupIsoToMulEquiv
    letI : Unique (Sylow p.val G) := Sylow.unique_of_normal P inferInstance
    exact (MulEquiv.piUnique (fun Q : Sylow p.val G => Q)).trans e.symm
  let e : realize (sylowProfile G) ≃* G := (MulEquiv.piCongrRight L).symm.trans E
  exact iso_of_mul_equiv e.toEquiv e.map_mul

theorem classes_subset_range (n : ℕ) :
    nilpotentClasses n ⊆ Set.range (@realizeClass n) := by
  rintro _ ⟨G, ⟨rfl,h⟩,rfl⟩
  letI := h
  exact ⟨sylowProfile G, realize_sylowProfile G⟩

instance profilesFinite (n : ℕ) : Finite (Profile n) := by
  letI (p : n.primeFactors) : Finite (orderClasses (p.val ^ n.factorization p.val)) :=
    (orderClasses_finite _).to_subtype
  unfold Profile
  infer_instance


theorem nilpotent_ncard_le (n : ℕ) :
    (nilpotentClasses n).ncard ≤ ∏ p ∈ n.primeFactors, g (p ^ n.factorization p) := by
  calc
    _ ≤ (Set.range (@realizeClass n)).ncard :=
      Set.ncard_le_ncard (classes_subset_range n) (Set.finite_range _)
    _ ≤ Nat.card (Profile n) := Nat.card_le_card_of_surjective (Set.rangeFactorization _) Set.rangeFactorization_surjective
    _ = ∏ p : n.primeFactors, g (p.val ^ n.factorization p.val) := by
      rw [Nat.card_pi]
      rfl
    _ = _ := Finset.prod_finset_coe (fun p => g (p ^ n.factorization p)) n.primeFactors

end Erdos1160.NilpotentCounts

end


section

namespace Erdos1160.CentralLifts

open scoped commutatorElement

variable {I J : Type} {p : ℕ}

abbrev Grp (R : J → FreeGroup I) := PresentedGroup (Set.range R)

def newRel (R : J → FreeGroup I) (c : J → Fin p) : Unit ⊕ (I ⊕ J) → FreeGroup (Option I)
  | .inl _ => FreeGroup.of none ^ p
  | .inr (.inl i) => ⁅FreeGroup.of (none : Option I), FreeGroup.of (some i)⁆
  | .inr (.inr j) => FreeGroup.map some (R j) * (FreeGroup.of none ^ (c j).val)⁻¹

abbrev Lift (R : J → FreeGroup I) (c : J → Fin p) := Grp (newRel R c)

def z (R : J → FreeGroup I) (c : J → Fin p) : Lift R c := PresentedGroup.of none

def old (R : J → FreeGroup I) (c : J → Fin p) (i : I) : Lift R c := PresentedGroup.of (some i)

theorem relation {A B : Type} (S : B → FreeGroup A) (j : B) :
    PresentedGroup.mk (Set.range S) (S j) = 1 :=
  PresentedGroup.one_of_mem ⟨j,rfl⟩

theorem z_pow (R : J → FreeGroup I) (c : J → Fin p) : z R c ^ p = 1 := by
  simpa only [newRel, map_pow, z, PresentedGroup.of] using relation (newRel R c) (.inl ())

theorem z_commutes_old (R : J → FreeGroup I) (c : J → Fin p) (i : I) :
    Commute (z R c) (old R c i) := by
  apply commutatorElement_eq_one_iff_commute.mp
  simpa only [newRel, map_commutatorElement, z, old, PresentedGroup.of] using
    relation (newRel R c) (.inr (.inl i))

theorem z_central (R : J → FreeGroup I) (c : J → Fin p) :
    z R c ∈ Subgroup.center (Lift R c) := by
  rw [Subgroup.center_eq_iInf (PresentedGroup.closure_range_of (Set.range (newRel R c)))]
  simp only [Subgroup.mem_iInf, Subgroup.mem_centralizer_singleton_iff]
  rintro _ ⟨_ | i,rfl⟩
  · rfl
  · exact (z_commutes_old R c i).eq

instance z_normal (R : J → FreeGroup I) (c : J → Fin p) :
    (Subgroup.zpowers (z R c)).Normal where
  conj_mem n hn g := by
    have hcenter : n ∈ Subgroup.center (Lift R c) := (Subgroup.zpowers_le.mpr (z_central R c)) hn
    have hc := Subgroup.mem_center_iff.mp hcenter g
    rwa [hc, mul_inv_cancel_right]

def inc (R : J → FreeGroup I) (c : J → Fin p) : FreeGroup I →* Lift R c :=
  (PresentedGroup.mk (Set.range (newRel R c))).comp (FreeGroup.map some)

theorem inc_rel (R : J → FreeGroup I) (c : J → Fin p) (j : J) :
    inc R c (R j) = z R c ^ (c j).val := by
  apply eq_of_mul_inv_eq_one
  simpa only [newRel, map_mul, map_inv, map_pow, inc, MonoidHom.comp_apply, z, PresentedGroup.of]
    using relation (newRel R c) (.inr (.inr j))

def quotientMap (R : J → FreeGroup I) (c : J → Fin p) :
    Grp R →* (Lift R c ⧸ Subgroup.zpowers (z R c)) :=
  QuotientGroup.lift _ ((QuotientGroup.mk' _).comp (inc R c)) (by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j,rfl⟩
    change (QuotientGroup.mk' _) (inc R c (R j)) = 1
    rw [inc_rel, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)

theorem quotientMap_old (R : J → FreeGroup I) (c : J → Fin p) (i : I) :
    quotientMap R c (PresentedGroup.of i) = (QuotientGroup.mk' _) (old R c i) := by rfl

theorem quotientMap_surjective (R : J → FreeGroup I) (c : J → Fin p) :
    Function.Surjective (quotientMap R c) := by
  intro y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.zpowers (z R c)) y
  change (QuotientGroup.mk' _) x ∈ (quotientMap R c).range
  have h : (quotientMap R c).range.comap (QuotientGroup.mk' (Subgroup.zpowers (z R c))) = ⊤ := by
    apply top_unique
    rw [← PresentedGroup.closure_range_of (Set.range (newRel R c))]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨_ | i,rfl⟩
    · change (QuotientGroup.mk' (Subgroup.zpowers (z R c))) (z R c) ∈ (quotientMap R c).range
      have hz : (QuotientGroup.mk' (Subgroup.zpowers (z R c))) (z R c) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
      rw [hz]
      exact Subgroup.one_mem _
    · exact ⟨PresentedGroup.of i,quotientMap_old R c i⟩
  exact (show x ∈ (quotientMap R c).range.comap (QuotientGroup.mk' _) by rw [h]; trivial)

theorem card_lift (R : J → FreeGroup I) (c : J → Fin p) [Finite (Grp R)] (hp : 0 < p) :
    Nat.card (Lift R c) ≤ Nat.card (Grp R) * p := by
  let N := Subgroup.zpowers (z R c)
  have hc : Nat.card N ≤ p := by
    rw [show Nat.card N = orderOf (z R c) from Nat.card_zpowers _]
    exact Nat.le_of_dvd hp (orderOf_dvd_iff_pow_eq_one.mpr (z_pow R c))
  rw [Nat.card_congr (Subgroup.groupEquivQuotientProdSubgroup (s := N)), Nat.card_prod]
  exact Nat.mul_le_mul (Nat.card_le_card_of_surjective (quotientMap R c) (quotientMap_surjective R c)) hc

theorem finite_lift (R : J → FreeGroup I) (c : J → Fin p) [Finite (Grp R)] (hp : 0 < p) :
    Finite (Lift R c) := by
  let N := Subgroup.zpowers (z R c)
  have hd := orderOf_dvd_iff_pow_eq_one.mpr (z_pow R c)
  let : Finite N := Nat.finite_of_card_ne_zero (by rw [show Nat.card N = orderOf (z R c) from Nat.card_zpowers _]; exact fun e => by simp [e] at hd; omega)
  let : Finite (Lift R c ⧸ N) := Finite.of_surjective (quotientMap R c) (quotientMap_surjective R c)
  exact Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := N)).symm

end Erdos1160.CentralLifts

end


section

namespace Erdos1160.CentralLifts

open scoped commutatorElement

variable {I J : Type} {p : ℕ}

theorem lift_surjection {U Q : Type} [Group U] [Group Q] [Finite U]
    (R : J → FreeGroup I) (q : U →* Q) (hq : Function.Surjective q)
    (u : U) (hu : orderOf u = p) (hcenter : u ∈ Subgroup.center U)
    (hker : q.ker = Subgroup.zpowers u) (e : Grp R →* Q) (he : Function.Surjective e) :
    ∃ c : J → Fin p, ∃ f : Lift R c →* U, Function.Surjective f := by
  classical
  choose x hx using (fun i : I => hq (e (PresentedGroup.of i)))
  let X := FreeGroup.lift x
  have hqX : q.comp X = e.comp (PresentedGroup.mk (Set.range R)) :=
    FreeGroup.ext_hom _ _ (fun i => by simpa [X, PresentedGroup.of] using hx i)
  have hrel (j : J) : X (R j) ∈ Subgroup.zpowers u := by
    rw [← hker, MonoidHom.mem_ker]
    change (q.comp X) (R j) = 1
    rw [hqX, MonoidHom.comp_apply, relation, map_one]
  have existsTwist (j : J) : ∃ t : Fin p, X (R j) = u ^ t.val := by
    have h := (isOfFinOrder_of_finite u).mem_zpowers_iff_mem_range_orderOf.mp (hrel j)
    obtain ⟨k,hk,heq⟩ := Finset.mem_image.mp h
    exact ⟨⟨k,hu ▸ Finset.mem_range.mp hk⟩,heq.symm⟩
  choose c hc using existsTwist
  let y : Option I → U := fun o => o.elim u x
  let Y := FreeGroup.lift y
  have hu1 : Y (FreeGroup.of none) = u := by simp [Y,y]
  have hxi (i : I) : Y (FreeGroup.of (some i)) = x i := by simp [Y,y]
  have hXY : Y.comp (FreeGroup.map some) = X := FreeGroup.ext_hom _ _ (fun i => by simp [Y,X,y])
  have rels : ∀ w ∈ Set.range (newRel R c), Y w = 1 := by
    rintro w ⟨(_ | (i | j)),rfl⟩
    · simpa only [newRel, map_pow, hu1, ← hu] using pow_orderOf_eq_one u
    · rw [newRel, map_commutatorElement, hu1, hxi, commutatorElement_eq_one_iff_mul_comm]
      exact (Subgroup.mem_center_iff.mp hcenter _).symm
    · simp only [newRel,map_mul,map_inv,map_pow,hu1]
      change (Y.comp (FreeGroup.map some)) (R j) * (u ^ (c j).val)⁻¹ = 1
      rw [hXY,hc,mul_inv_cancel]
  let f : Lift R c →* U := PresentedGroup.toGroup rels
  have fgen (i : Option I) : f (PresentedGroup.of i) = y i := PresentedGroup.toGroup.of rels
  have hcomp : (q.comp f).comp (inc R c) = e.comp (PresentedGroup.mk (Set.range R)) := by
    apply FreeGroup.ext_hom
    intro i
    change q (f (PresentedGroup.of (some i))) = e (PresentedGroup.of i)
    rw [fgen]
    exact hx i
  refine ⟨c,f,?_⟩
  have uin : u ∈ f.range := ⟨PresentedGroup.of none, fgen none⟩
  have kernel : q.ker ≤ f.range := hker ▸ (Subgroup.zpowers_le.mpr uin)
  intro a
  obtain ⟨b,hb⟩ := he (q a)
  obtain ⟨w,rfl⟩ := PresentedGroup.mk_surjective (Set.range R) b
  let v := inc R c w
  have qv : q (f v) = q a := (DFunLike.congr_fun hcomp w).trans hb
  have ha : a * (f v)⁻¹ ∈ q.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,qv,mul_inv_cancel]
  obtain ⟨r,hr⟩ := kernel ha
  exact ⟨r*v,by rw [map_mul,hr,inv_mul_cancel_right]⟩

theorem exists_central_prime {p k : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (h : Nat.card G = p^(k+1)) :
    ∃ u : G, u ∈ Subgroup.center G ∧ orderOf u = p := by
  obtain ⟨j,hj,hz⟩ := IsPGroup.card_center_eq_prime_pow h (by omega)
  obtain ⟨t,ht⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center G) p
    (hz ▸ (dvd_pow_self _ (Nat.ne_of_gt hj)))
  exact ⟨t.val,t.property,(Subgroup.orderOf_coe t).trans ht⟩

theorem normal_zpowers_of_central {G : Type} [Group G] (u : G) (hz : u ∈ Subgroup.center G) :
    (Subgroup.zpowers u).Normal where
  conj_mem n hn g := by
    have hc := Subgroup.mem_center_iff.mp ((Subgroup.zpowers_le.mpr hz) hn) g
    rwa [hc,mul_inv_cancel_right]

theorem card_quotient_prime {G : Type} [Group G] {u : G}
    [_n : (Subgroup.zpowers u).Normal] {p k : ℕ} (hp : 0 < p)
    (ho : orderOf u = p) (h : Nat.card G = p^(k+1)) :
    Nat.card (G ⧸ Subgroup.zpowers u) = p^k := by
  apply Nat.mul_left_cancel hp
  calc
    p * Nat.card (G ⧸ Subgroup.zpowers u) = Nat.card (Subgroup.zpowers u) * (Subgroup.zpowers u).index := by
      rw [Nat.card_zpowers, ho, Subgroup.index_eq_card]
    _ = Nat.card G := Subgroup.card_mul_index _
    _ = p*p^k := by rw [h, pow_succ, mul_comm]

end Erdos1160.CentralLifts

end


section

namespace Erdos1160.CentralLifts

def Gen : ℕ → Type
  | 0 => Empty
  | k + 1 => Option (Gen k)

def Rel : ℕ → Type
  | 0 => Empty
  | k + 1 => Unit ⊕ (Gen k ⊕ Rel k)

def Codes (p : ℕ) : ℕ → Type
  | 0 => Unit
  | k + 1 => Codes p k × (Rel k → Fin p)

def relations {p : ℕ} : {k : ℕ} → Codes p k → Rel k → FreeGroup (Gen k)
  | 0, _, r => nomatch r
  | k + 1, c, r => newRel (relations (k := k) c.1) c.2 r

instance genFinite (k : ℕ) : Finite (Gen k) := by
  induction k with
  | zero => exact inferInstanceAs (Finite Empty)
  | succ k ih => exact inferInstanceAs (Finite (Option (Gen k)))

instance relFinite (k : ℕ) : Finite (Rel k) := by
  induction k with
  | zero => exact inferInstanceAs (Finite Empty)
  | succ k ih => exact inferInstanceAs (Finite (Unit ⊕ (Gen k ⊕ Rel k)))

instance codeFinite (p k : ℕ) : Finite (Codes p k) := by
  induction k with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ k ih => exact inferInstanceAs (Finite (Codes p k × (Rel k → Fin p)))

theorem card_gen (k : ℕ) : Nat.card (Gen k) = k := by
  induction k with
  | zero => simp [Gen]
  | succ k ih =>
    change Nat.card (Option (Gen k)) = k+1
    letI := Fintype.ofFinite (Gen k)
    simpa only [Nat.card_eq_fintype_card, Fintype.card_option] using congrArg (· + 1) ih

theorem twice_card_rel (k : ℕ) : 2 * Nat.card (Rel k) = k*(k+1) := by
  induction k with
  | zero => simp [Rel]
  | succ k ih =>
    change 2 * Nat.card (Unit ⊕ (Gen k ⊕ Rel k)) = (k+1)*(k+1+1)
    simp only [Nat.card_sum, Nat.card_unique, card_gen]
    nlinarith only [ih]

theorem card_codes_succ (p k : ℕ) :
    Nat.card (Codes p (k+1)) = Nat.card (Codes p k) * p ^ Nat.card (Rel k) := by
  change Nat.card (Codes p k × (Rel k → Fin p)) = _
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin]

theorem card_codes_pow_six_le (p k : ℕ) (hp : 0 < p) :
    (Nat.card (Codes p k))^6 ≤ p^(k^3) := by
  induction k with
  | zero => simp [Codes]
  | succ k ih =>
    rw [card_codes_succ, mul_pow, ← pow_mul]
    calc
      _ ≤ p^(k^3) * p^(Nat.card (Rel k)*6) := Nat.mul_le_mul_right _ ih
      _ = p^(k^3 + Nat.card (Rel k)*6) := (pow_add _ _ _).symm
      _ ≤ p^((k+1)^3) := Nat.pow_le_pow_right hp (by
        have h := twice_card_rel k
        nlinarith only [h])

end Erdos1160.CentralLifts

end


section

namespace Erdos1160.CentralLifts

open CategoryTheory

abbrev Model {p k : ℕ} (c : Codes p k) := Grp (relations c)

theorem trivial_zero {p : ℕ} (c : Codes p 0) : Subsingleton (Model c) := by
  let : IsEmpty (Gen 0) := inferInstanceAs (IsEmpty Empty)
  have h := PresentedGroup.closure_range_of (Set.range (relations c))
  rw [Set.range_eq_empty (PresentedGroup.of : Gen 0 → Model c), Subgroup.closure_empty] at h
  exact (subsingleton_iff_forall_eq (1 : Model c)).2 (fun g =>
    ((Subgroup.eq_bot_iff_forall _).mp h.symm) g trivial)

theorem finite_model {p : ℕ} (hp : 0 < p) (k : ℕ) (c : Codes p k) : Finite (Model c) := by
  induction k with
  | zero => let := trivial_zero c; infer_instance
  | succ k ih =>
    let : Finite (Model c.1) := ih c.1
    exact finite_lift (relations c.1) c.2 hp

theorem card_model {p : ℕ} (hp : 0 < p) (k : ℕ) (c : Codes p k) : Nat.card (Model c) ≤ p^k := by
  induction k with
  | zero =>
    let := trivial_zero c
    rw [Nat.card_unique, pow_zero]
  | succ k ih =>
    let : Finite (Model c.1) := finite_model hp _ _
    exact (card_lift (relations c.1) c.2 hp).trans (by
      rw [pow_succ]; exact Nat.mul_le_mul_right _ (ih c.1))

theorem covered {p : ℕ} (hp : p.Prime) (k : ℕ) (G : Type) [Group G] [Finite G]
    (hG : Nat.card G = p^k) :
    ∃ c : Codes p k, ∃ f : Model c →* G, Function.Surjective f := by
  let : Fact p.Prime := ⟨hp⟩
  induction k generalizing G with
  | zero =>
    have hone : Nat.card G = 1 := hG.trans (pow_zero _)
    let : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hone).1
    exact ⟨(),1,fun g => ⟨1,Subsingleton.elim _ _⟩⟩
  | succ k ih =>
    obtain ⟨u,hz,ho⟩ := exists_central_prime hG
    let N := Subgroup.zpowers u
    let : N.Normal := normal_zpowers_of_central u hz
    have hQ := card_quotient_prime hp.pos ho hG
    obtain ⟨c,f,hf⟩ := ih (G ⧸ N) hQ
    obtain ⟨j,v,hv⟩ := lift_surjection (relations c) (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
      u ho hz (QuotientGroup.ker_mk' N) f hf
    exact ⟨(c,j),v,hv⟩

noncomputable def classOfModel {p k : ℕ} (hp : 0 < p) (c : Codes p k) :
    Quotient (isIsomorphicSetoid FiniteGrp.{0}) := by
  let : Finite (Model c) := finite_model hp _ _
  exact Quotient.mk _ (FiniteGrp.of (Model c))

theorem g_le_card_codes {p : ℕ} (hp : p.Prime) (k : ℕ) :
    g (p^k) ≤ Nat.card (Codes p k) := by
  let f := @classOfModel p k hp.pos
  have h : Tables.orderClasses (p^k) ⊆ Set.range f := by
    rintro _ ⟨G,hG,rfl⟩
    obtain ⟨c,v,hv⟩ := covered hp k G hG
    let : Finite (Model c) := finite_model hp.pos _ _
    have hcard : Nat.card (Model c) = Nat.card G :=
      le_antisymm ((card_model hp.pos _ _).trans (le_of_eq (show Nat.card G = p^k from hG).symm))
        (Nat.card_le_card_of_surjective v hv)
    let e := MulEquiv.ofBijective v ((Nat.bijective_iff_surjective_and_card v).2 ⟨hv,hcard⟩)
    exact ⟨c,Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) e.toGrpIso⟩⟩
  calc
    g (p^k) ≤ (Set.range f).ncard := Set.ncard_le_ncard h (Set.finite_range f)
    _ ≤ Nat.card (Codes p k) := Nat.card_le_card_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective


theorem prime_power_upper {p : ℕ} (hp : p.Prime) (k : ℕ) :
    g (p^k)^6 ≤ p^(k^3) :=
  (Nat.pow_le_pow_left (g_le_card_codes hp k) 6).trans (card_codes_pow_six_le p k hp.pos)

end Erdos1160.CentralLifts

end


section

namespace Erdos1160Enumeration


theorem odd_power_exponent {p k m : ℕ} (hp : 3 ≤ p) (hn : p^k ≤ 2^m) :
    11*k ≤ 7*m := by
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  calc
    (2 : ℕ)^(11*k) = (2^11)^k := Nat.pow_mul _ _ _
    _ ≤ (3^7)^k := Nat.pow_le_pow_left (by decide) _
    _ = (3^k)^7 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 7 k]
    _ ≤ (2^m)^7 := Nat.pow_le_pow_left ((Nat.pow_le_pow_left hp k).trans hn) 7
    _ = 2^(7*m) := by rw [← Nat.pow_mul, Nat.mul_comm]

end Erdos1160Enumeration

end


section



namespace Erdos1160.NilpotentCounts
open Erdos1160.Tables
open scoped BigOperators

theorem mixed_nilpotent_upper {m n : ℕ} (hn : 0 < n) (hnm : n ≤ 2^m) :
    (nilpotentClasses n).ncard^6 ≤ g (2^(n.factorization 2))^6 *
      2^((m - n.factorization 2) * (7*(m - n.factorization 2)/11)^2) := by
  let a := n.factorization 2
  let K := 7*(m-a)/11
  let s := n.primeFactors.erase 2
  let q := ∏ p ∈ s, p ^ n.factorization p
  have ha : a ≤ m := Nat.factorization_le_of_le_pow hnm
  have he : 2^a * q = n := by
    rw [Nat.prod_primeFactors_pow_factorization hn.ne']
    change 2^a * q = ∏ p ∈ n.primeFactors, p^n.factorization p
    by_cases h2 : 2 ∈ n.primeFactors
    · exact Finset.mul_prod_erase _ (fun p => p ^ n.factorization p) h2
    · have hzero : a = 0 := Finsupp.notMem_support_iff.mp h2
      simp [q,s,hzero,Finset.erase_eq_of_notMem h2]
  have hq : 0 < q := Finset.prod_pos (fun p hp => Nat.pow_pos
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos)
  have hqm : q ≤ 2^(m-a) := by
    apply Nat.le_of_mul_le_mul_left (c := 2^a) _ (Nat.pow_pos (by decide : 0 < 2))
    rw [he, ← pow_add, Nat.add_sub_of_le ha]
    exact hnm
  have split : ∏ p ∈ n.primeFactors, g (p^n.factorization p) ≤
      g (2^a) * ∏ p ∈ s, g (p^n.factorization p) := by
    by_cases h2 : 2 ∈ n.primeFactors
    · exact (Finset.mul_prod_erase _ (fun p => g (p ^ n.factorization p)) h2).ge
    · have hpos := g_pos (Nat.pow_pos (by decide : 0 < 2) (n := a))
      simpa [s,Finset.erase_eq_of_notMem h2] using
        (Nat.mul_le_mul_right (∏ p ∈ n.primeFactors, g (p ^ n.factorization p))
          (show 1 ≤ g (2^a) from hpos))
  have hbound (p : ℕ) (hp : p ∈ s) :
      g (p^n.factorization p)^6 ≤ (p^n.factorization p)^(K^2) := by
    let k := n.factorization p
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hge : 3 ≤ p := by
      have := Finset.ne_of_mem_erase hp
      have := hpr.two_le
      omega
    have hd : p^k ∣ q := Finset.dvd_prod_of_mem (fun z => z ^ n.factorization z) hp
    have hslope := Erdos1160Enumeration.odd_power_exponent hge ((Nat.le_of_dvd hq hd).trans hqm)
    have hk : k ≤ K := by dsimp [K]; omega
    calc
      _ ≤ p^(k^3) := Erdos1160.CentralLifts.prime_power_upper hpr k
      _ = (p^k)^(k^2) := by rw [← Nat.pow_mul]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (Nat.pow_pos hpr.pos) (Nat.pow_le_pow_left hk 2)
  calc
    _ ≤ (g (2^a) * ∏ p ∈ s, g (p^n.factorization p))^6 :=
      Nat.pow_le_pow_left ((nilpotent_ncard_le n).trans split) 6
    _ = g (2^a)^6 * ∏ p ∈ s, g (p^n.factorization p)^6 := by rw [mul_pow, Finset.prod_pow]
    _ ≤ g (2^a)^6 * ∏ p ∈ s, (p^n.factorization p)^(K^2) :=
      Nat.mul_le_mul_left _ (Finset.prod_le_prod' hbound)
    _ = g (2^a)^6 * q^(K^2) := by rw [Finset.prod_pow]
    _ ≤ g (2^a)^6 * (2^(m-a))^(K^2) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqm _)
    _ = _ := by rw [← Nat.pow_mul]

end Erdos1160.NilpotentCounts

end


section



namespace Erdos1160.PresentationCount

open CategoryTheory


theorem card_le_of_fiber_bound {A B : Type*} [Finite A] [Finite B] (f : A → B)
    (M : ℕ) (h : ∀ b : B, Nat.card {a : A // f a = b} ≤ M) :
    Nat.card A ≤ Nat.card B * M := by
  classical
  let : Fintype B := Fintype.ofFinite B
  calc
    Nat.card A = ∑ b : B, Nat.card {a : A // f a = b} := by
      rw [← Nat.card_sigma]
      exact (Nat.card_congr (Equiv.sigmaFiberEquiv f)).symm
    _ ≤ ∑ _b : B, M := Finset.sum_le_sum (fun b _ => h b)
    _ = Nat.card B * M := by simp [Nat.card_eq_fintype_card]

end Erdos1160.PresentationCount

end


section

namespace Erdos1160.PresentationCount

open CategoryTheory


theorem card_le_of_relative_codes {A C : Type*} [Finite A] [Finite C] {n : ℕ}
    (X : A → FiniteGrp.{0}) (hN : ∀ a, Nat.card (X a) = n)
    (code : ∀ a b : A, (X a ≃* X b) → C)
    (sep : ∀ (a b r : A) (e : X a ≃* X r) (f : X b ≃* X r),
      code a r e = code b r f → a = b) :
    Nat.card A ≤ Erdos1160.g n * Nat.card C := by
  classical
  let classOf (a : A) : Tables.orderClasses n := ⟨Quotient.mk _ (X a), X a, hN a, rfl⟩
  let : Finite (Tables.orderClasses n) := (Tables.orderClasses_finite n).to_subtype
  apply card_le_of_fiber_bound classOf (Nat.card C)
  intro c
  let F := {a : A // classOf a = c}
  by_cases hn : Nonempty F
  · let r := Classical.choice hn
    have sameClass (a : F) : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (X a.val)
        = Quotient.mk _ (X r.val) :=
      congrArg Subtype.val (a.property.trans r.property.symm)
    let transport (a : F) : X a.val ≃* X r.val :=
      ((inducedFunctor FiniteGrp.toGrp).mapIso
        (Classical.choice (Quotient.exact (sameClass a)))).groupIsoToMulEquiv
    let encode (a : F) : C := code a.val r.val (transport a)
    exact Nat.card_le_card_of_injective encode (fun {a b} h =>
      Subtype.ext (sep a.val b.val r.val (transport a) (transport b) h))
  · have empty : IsEmpty F := not_nonempty_iff.mp hn
    change Nat.card F ≤ Nat.card C
    simp

end Erdos1160.PresentationCount

end


section

namespace Erdos1160Growth

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]


structure BilinearExtension (B : V →+ V →+ W) where
  base : V
  fiber : W

namespace BilinearExtension

variable {B : V →+ V →+ W}

theorem ext {x y : BilinearExtension B} (hb : x.base = y.base)
    (hf : x.fiber = y.fiber) : x = y := by
  cases x
  cases y
  congr

instance : Mul (BilinearExtension B) :=
  ⟨fun x y => ⟨x.base + y.base, x.fiber + y.fiber + B x.base y.base⟩⟩

instance : One (BilinearExtension B) := ⟨⟨0,0⟩⟩

instance : Inv (BilinearExtension B) :=
  ⟨fun x => ⟨-x.base, -x.fiber + B x.base x.base⟩⟩

@[simp] theorem mul_base (x y : BilinearExtension B) :
    (x*y).base = x.base + y.base := rfl
@[simp] theorem mul_fiber (x y : BilinearExtension B) :
    (x*y).fiber = x.fiber + y.fiber + B x.base y.base := rfl
@[simp] theorem inv_base (x : BilinearExtension B) : (x⁻¹).base = -x.base := rfl
@[simp] theorem inv_fiber (x : BilinearExtension B) :
    (x⁻¹).fiber = -x.fiber + B x.base x.base := rfl
@[simp] theorem one_base : (1 : BilinearExtension B).base = 0 := rfl
@[simp] theorem one_fiber : (1 : BilinearExtension B).fiber = 0 := rfl

instance : Group (BilinearExtension B) where
  mul_assoc x y z := by
    apply BilinearExtension.ext <;> simp [map_add] <;> abel
  one_mul x := by
    apply BilinearExtension.ext <;> simp
  mul_one x := by
    apply BilinearExtension.ext <;> simp
  inv_mul_cancel x := by
    apply BilinearExtension.ext <;> simp

def projection (B : V →+ V →+ W) : BilinearExtension B →* Multiplicative V where
  toFun x := Multiplicative.ofAdd x.base
  map_mul' _ _ := rfl
  map_one' := rfl

def coordinateEquiv (B : V →+ V →+ W) : BilinearExtension B ≃ V × W where
  toFun x := (x.base, x.fiber)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card (B : V →+ V →+ W) :
    Nat.card (BilinearExtension B) = Nat.card V * Nat.card W := by
  rw [Nat.card_congr (coordinateEquiv B), Nat.card_prod]

open scoped commutatorElement

theorem commutator_formula (x y : BilinearExtension B) :
    ⁅x, y⁆ = ⟨0, B x.base y.base - B y.base x.base⟩ := by
  rw [commutatorElement_def]
  apply BilinearExtension.ext <;> simp [map_add, map_neg]
  abel

variable {V' W' : Type*} [AddCommGroup V'] [AddCommGroup W'] {C : V' →+ V' →+ W'}

end BilinearExtension

end Erdos1160Growth

end


section

open scoped BigOperators commutatorElement

namespace Erdos1160Growth.SharpFamily

abbrev V (d : ℕ) := Fin d → ZMod 2
abbrev Slot (d s : ℕ) := (Σ i : Fin d, Fin i.val) ⊕ Fin (d-s)
abbrev Param (d s : ℕ) := Slot d s → V s

variable {d s : ℕ}

def basis {k : ℕ} (i : Fin k) : V k := Pi.single i 1

def entry (t : Param d s) (i j : Fin d) : V s :=
  if h : j < i then t (.inl ⟨i, ⟨j.val,h⟩⟩)
  else if i = j then
    if hl : i.val < s then basis ⟨i.val, hl⟩
    else t (.inr ⟨i.val - s, by have := i.isLt; omega⟩)
  else 0

theorem entry_fixed {t : Param d s} (i : Fin s) (hs : s ≤ d) :
    entry t (Fin.castLE hs i) (Fin.castLE hs i) = basis i := by
  simp [entry, i.isLt]

theorem entry_upper {t : Param d s} {i j : Fin d} (h : i < j) : entry t i j = 0 := by
  simp [entry, not_lt_of_ge (le_of_lt h), ne_of_lt h]

theorem entry_injective {t u : Param d s} (h : ∀ i j, entry t i j = entry u i j) : t = u := by
  funext k
  rcases k with ⟨i,j⟩ | k
  · let j' : Fin d := ⟨j.val, j.isLt.trans i.isLt⟩
    have hj : j' < i := j.isLt
    simpa [entry,hj,j'] using h i j'
  · have hk : s + k.val < d := by have := k.isLt; omega
    let i : Fin d := ⟨s + k.val, hk⟩
    have hi : ¬ i.val < s := by simp [i]
    simpa [entry,hi,i] using h i i

def form (t : Param d s) : V d →+ V d →+ V s where
  toFun a :=
    { toFun := fun b k => ∑ i, ∑ j, a i * b j * entry t i j k
      map_zero' := by funext k; simp
      map_add' := by
        intro b c
        funext k
        simp [mul_add, add_mul, Finset.sum_add_distrib] }
  map_zero' := by ext b k; simp
  map_add' := by
    intro a b
    ext c k
    simp [add_mul, Finset.sum_add_distrib]

abbrev G (t : Param d s) := BilinearExtension (form t)

def gen (t : Param d s) (i : Fin d) : G t := ⟨basis i, 0⟩
def Z (t : Param d s) (z : V s) : G t := ⟨0, z⟩

lemma eval_basis (t : Param d s) (i j : Fin d) :
    form t (basis i) (basis j) = entry t i j := by
  funext k
  change (∑ a, ∑ b, basis i a * basis j b * entry t a b k) = _
  simp [basis, Pi.single_apply, ite_mul, mul_ite, Finset.sum_ite_eq']

theorem double_zero {k : ℕ} (v : V k) : v + v = 0 := by
  funext j
  exact (show ∀ x : ZMod 2, x + x = 0 by decide) (v j)

theorem gen_sq (t : Param d s) (i : Fin d) : gen t i * gen t i = Z t (entry t i i) := by
  apply BilinearExtension.ext
  · exact double_zero (basis i)
  · change 0 + 0 + form t (basis i) (basis i) = entry t i i
    rw [zero_add, zero_add, eval_basis]

theorem gen_comm (t : Param d s) (i j : Fin d) (h : j < i) :
    ⁅gen t i, gen t j⁆ = Z t (entry t i j) := by
  rw [BilinearExtension.commutator_formula]
  apply BilinearExtension.ext
  · rfl
  · change form t (basis i) (basis j) - form t (basis j) (basis i) = _
    rw [eval_basis, eval_basis, entry_upper h, sub_zero]
    rfl

theorem Z_injective (t : Param d s) : Function.Injective (Z t) :=
  fun _ _ h => congrArg BilinearExtension.fiber h

theorem Z_add (t : Param d s) (u v : V s) : Z t (u + v) = Z t u * Z t v := by
  apply BilinearExtension.ext <;> simp [Z]

end Erdos1160Growth.SharpFamily

end


section

namespace Erdos1160Growth.BilinearExtension

open scoped commutatorElement

private theorem sharpAux_double_zero {s : ℕ} (w : Fin s → ZMod 2) : w+w = 0 := by
  funext i
  have h : ∀ z : ZMod 2, z+z = 0 := by decide
  exact h (w i)

theorem lift_square_eq_of_base_eq {V : Type*} [AddCommGroup V] {s : ℕ}
    {B : V →+ V →+ (Fin s → ZMod 2)} {a b : BilinearExtension B} (h : a.base = b.base) :
    a * a = b * b := by
  apply BilinearExtension.ext
  · simp only [mul_base, h]
  · simp only [mul_fiber, sharpAux_double_zero, zero_add, h]

theorem lift_commutator_eq_of_base_eq {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    {B : V →+ V →+ W} {a b c d : BilinearExtension B}
    (hac : a.base = c.base) (hbd : b.base = d.base) :
    ⁅a,b⁆ = ⁅c,d⁆ := by
  rw [commutator_formula, commutator_formula, hac, hbd]

end Erdos1160Growth.BilinearExtension

end


section

namespace Erdos1160Growth.SharpFamily

open scoped commutatorElement

variable {d s : ℕ}


theorem map_Z_agree {R : Type*} [Group R] {t u : Param d s}
    (e : G t →* R) (f : G u →* R)
    (h : ∀ i : Fin s, e (Z t (basis i)) = f (Z u (basis i))) (w : V s) :
    e (Z t w) = f (Z u w) := by
  have hz : e (Z t 0) = f (Z u 0) := e.map_one.trans f.map_one.symm
  induction w using Pi.single_induction with
  | zero => exact hz
  | add a b ha hb => rw [Z_add, Z_add, map_mul, map_mul, ha, hb]
  | single i x =>
    have bit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases bit x with rfl | rfl
    · simpa only [Pi.single_zero] using hz
    · exact h i


theorem recover_of_equal_base (hs : s ≤ d) (t u r : Param d s)
    (e : G t ≃* G r) (f : G u ≃* G r)
    (h : ∀ i : Fin d, (e (gen t i)).base = (f (gen u i)).base) : t = u := by
  have hsquare (i : Fin d) : e (Z t (entry t i i)) = f (Z u (entry u i i)) := by
    rw [← gen_sq, ← gen_sq, map_mul, map_mul]
    exact BilinearExtension.lift_square_eq_of_base_eq (h i)
  have hfix (i : Fin s) : e (Z t (basis i)) = f (Z u (basis i)) := by
    simpa only [entry_fixed i hs] using hsquare (Fin.castLE hs i)
  have recover {v w : V s} (hv : e (Z t v) = f (Z u w)) : v = w := by
    have hsame := map_Z_agree e.toMonoidHom f.toMonoidHom hfix v
    exact Z_injective u (f.injective (hsame.symm.trans hv))
  apply entry_injective
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [entry_upper hij, entry_upper hij]
  · exact recover (hsquare i)
  · apply recover
    rw [← gen_comm t i j hji, ← gen_comm u i j hji, map_commutatorElement, map_commutatorElement]
    exact BilinearExtension.lift_commutator_eq_of_base_eq (h i) (h j)

end Erdos1160Growth.SharpFamily

end


section

namespace Erdos1160Growth.SharpFamily

theorem triangular_card (d : ℕ) :
    Nat.card ((i : Fin d) × Fin i.val) = d * (d - 1) / 2 := by
  rw [Nat.card_sigma]
  simp only [Nat.card_fin]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) d).trans (Finset.sum_range_id d)

end Erdos1160Growth.SharpFamily

end


section

namespace Erdos1160Growth.SharpFamily

private instance {d s : ℕ} (t : Param d s) : Finite (G t) :=
  Finite.of_equiv _ (BilinearExtension.coordinateEquiv (form t)).symm

private def bundled {d s : ℕ} (t : Param d s) : FiniteGrp.{0} := FiniteGrp.of (G t)

private theorem bundled_order {d s : ℕ} (t : Param d s) : Nat.card (bundled t) = 2 ^ (d+s) := by
  change Nat.card (BilinearExtension (form t)) = _
  rw [BilinearExtension.card]
  simp only [V, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_add]

theorem parameter_card {d s : ℕ} (hs : s ≤ d) :
    Nat.card (Param d s) = 2 ^ (s * (d * (d - 1) / 2 + d - s)) := by
  change Nat.card (Slot d s → Fin s → ZMod 2) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul]
  unfold Slot
  rw [Nat.card_sum, triangular_card, Nat.card_fin]
  have h : d * (d - 1) / 2 + (d - s) = d * (d - 1) / 2 + d - s := by omega
  rw [h]


theorem sharp_parameter_lower {d s : ℕ} (hs : s ≤ d) :
    2 ^ (s * (d * (d - 1) / 2 + d - s)) ≤
      Erdos1160.g (2 ^ (d+s)) * 2 ^ (d*d) := by
  let code (a r : Param d s) (e : bundled a ≃* bundled r) (i : Fin d) : V d :=
    (e (gen a i) : G r).base
  have sep (a b r : Param d s) (e : bundled a ≃* bundled r) (f : bundled b ≃* bundled r)
      (h : code a r e = code b r f) : a = b :=
    recover_of_equal_base hs a b r e f (congrFun h)
  have h := Erdos1160.PresentationCount.card_le_of_relative_codes bundled bundled_order code sep
  rw [parameter_card hs] at h
  change _ ≤ _ * Nat.card (Fin d → Fin d → ZMod 2) at h
  simpa only [Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul] using h

end Erdos1160Growth.SharpFamily

end


section

namespace Erdos1160Growth.SharpFamily

private theorem converted_bound (m d s : ℕ) (hs : s ≤ d) (horder : d+s=m)
    (hexp : 2*m^3 + (d*d)*27 ≤ (s*(d*(d-1)/2+d-s))*27 + 12*m^2) :
    2^(2*m^3) ≤ Erdos1160.g (2^m)^27 * 2^(12*m^2) := by
  have count := Nat.pow_le_pow_left (sharp_parameter_lower hs) 27
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, horder] at count
  apply Nat.le_of_mul_le_mul_right (c := 2^((d*d)*27)) _ (Nat.pow_pos (by decide))
  calc
    2^(2*m^3) * 2^((d*d)*27) = 2^(2*m^3+(d*d)*27) := (pow_add _ _ _).symm
    _ ≤ 2^((s*(d*(d-1)/2+d-s))*27+12*m^2) := Nat.pow_le_pow_right (by decide) hexp
    _ = _ := pow_add _ _ _
    _ ≤ (Erdos1160.g (2^m)^27 * 2^((d*d)*27)) * 2^(12*m^2) :=
      Nat.mul_le_mul_right _ count
    _ = _ := Nat.mul_right_comm _ _ _

private theorem triangle_even (u : ℕ) :
    (2*u)*(2*u-1)/2 = u*(2*u-1) := by
  rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]

private theorem triangle_odd (u : ℕ) :
    (2*u+1)*(2*u+1-1)/2 = (2*u+1)*u := by
  have h : 2*u+1-1 = 2*u := by omega
  rw [h, show (2*u+1)*(2*u) = (2*u+1)*u*2 by ring, Nat.mul_div_cancel _ (by decide)]


theorem higman_lower_all (m : ℕ) (hm : 3 ≤ m) :
    2^(2*m^3) ≤ Erdos1160.g (2^m)^27 * 2^(12*m^2) := by
  let k := m/3-1
  have cases_m : m=3*(k+1) ∨ m=3*(k+1)+1 ∨ m=3*(k+1)+2 := by
    dsimp [k]
    omega
  have even_pred : 2*(k+1)-1 = 2*k+1 := by omega
  rcases cases_m with h | h | h
  · apply converted_bound m (2*(k+1)) (k+1) (by omega) (by omega)
    rw [h, triangle_even, even_pred]
    have sub_id : (k+1)*(2*k+1)+2*(k+1)-(k+1) = (k+1)*(2*k+1)+(k+1) := by omega
    rw [sub_id]
    exact le_of_eq (by ring)
  · apply converted_bound m (2*(k+1)) (k+2) (by omega) (by omega)
    rw [h, triangle_even, even_pred]
    have sub_id : (k+1)*(2*k+1)+2*(k+1)-(k+2) = (k+1)*(2*k+1)+k := by omega
    rw [sub_id]
    apply Nat.le.intro (k := 27*k+10)
    ring
  · apply converted_bound m (2*(k+1)+1) (k+2) (by omega) (by omega)
    rw [h, triangle_odd]
    have sub_id : (2*(k+1)+1)*(k+1)+(2*(k+1)+1)-(k+2) =
        (2*(k+1)+1)*(k+1)+(k+1) := by omega
    rw [sub_id]
    apply Nat.le.intro (k := 18*k+23)
    ring

end Erdos1160Growth.SharpFamily

end


section

namespace Erdos1160.Cancellation

abbrev C₂ := Multiplicative (Fin 2)

lemma c2_square (x : C₂) : x*x=1 := by
  have h : ∀ t : C₂, t * t = 1 := by decide
  exact h x

lemma endo_dichotomy (f : C₂ →* C₂) : (∀ x, f x = x) ∨ (∀ x, f x = 1) := by
  let t : C₂ := Multiplicative.ofAdd 1
  have exhaust : ∀ x : C₂, x = 1 ∨ x = t := by decide
  rcases exhaust (f t) with ht | ht
  · right
    intro x
    rcases exhaust x with rfl | rfl
    · exact map_one _
    · exact ht
  · left
    intro x
    rcases exhaust x with rfl | rfl
    · exact map_one _
    · exact ht

lemma mul_middle {K : Type*} [Group K] {x y u v : K} (h : Commute y u) :
    (x*y)*(u*v) = (x*u)*(y*v) := by
  calc
    _ = x * ((y*u)*v) := by simp [mul_assoc]
    _ = x * ((u*y)*v) := by rw [h.eq]
    _ = _ := by simp [mul_assoc]

def pairMul {A K : Type*} [Group A] [Group K] (f g : A →* K)
    (hc : ∀ x y, Commute (g x) (f y)) : A →* K where
  toFun x := f x * g x
  map_one' := by simp
  map_mul' x y := by simpa only [map_mul] using (mul_middle (x := f x) (v := g y) (hc x y)).symm

lemma common_section {K : Type*} [Group K] (p q : K →* C₂) (s t : C₂ →* K)
    (hs : ∀ x, p (s x) = x) (ht : ∀ x, q (t x) = x)
    (sc : ∀ x k, Commute (s x) k) (tc : ∀ x k, Commute (t x) k) :
    ∃ u : C₂ →* K, (∀ x, p (u x) = x) ∧ (∀ x, q (u x) = x) ∧ (∀ x k, Commute (u x) k) := by
  rcases endo_dichotomy (q.comp s) with h | h
  · exact ⟨s,hs,h,sc⟩
  rcases endo_dichotomy (p.comp t) with j | j
  · exact ⟨t,j,ht,tc⟩
  refine ⟨pairMul s t (fun x y => tc x (s y)), ?_, ?_, ?_⟩
  · intro x
    change p (s x * t x) = x
    have htx : p (t x) = 1 := j x
    simp [hs, htx]
  · intro x
    change q (s x * t x) = x
    have hsx : q (s x) = 1 := h x
    simp [ht, hsx]
  · intro x k
    exact (sc x k).mul_left (tc x k)

def project {K : Type*} [Group K] (p : K →* C₂) (s : C₂ →* K)
    (sc : ∀ x k, Commute (s x) k) : K →* K :=
  pairMul (MonoidHom.id K) (s.comp p) (fun x y => sc (p x) y)

lemma project_mem {K : Type*} [Group K] (p : K →* C₂) (s : C₂ →* K)
    (hs : ∀ x, p (s x) = x) (sc : ∀ x k, Commute (s x) k) (x : K) :
    project p s sc x ∈ p.ker := by
  change p (x * s (p x)) = 1
  rw [map_mul, hs, c2_square]

lemma project_roundtrip {K : Type*} [Group K] (p q : K →* C₂) (s : C₂ →* K)
    (hp : ∀ x, p (s x) = x) (sc : ∀ x k, Commute (s x) k) (x : K) (hx : p x = 1) :
    project p s sc (project q s sc x) = x := by
  change (x * s (q x)) * s (p (x * s (q x))) = x
  rw [map_mul, hx, one_mul, hp, mul_assoc, ← map_mul, c2_square, map_one, mul_one]

def kernelEquiv {K : Type*} [Group K] (p q : K →* C₂) (s : C₂ →* K)
    (hp : ∀ x, p (s x) = x) (hq : ∀ x, q (s x) = x) (sc : ∀ x k, Commute (s x) k) :
    p.ker ≃* q.ker where
  toFun x := ⟨project q s sc x, project_mem q s hq sc x⟩
  invFun y := ⟨project p s sc y, project_mem p s hp sc y⟩
  left_inv x := Subtype.ext (project_roundtrip p q s hp sc x x.property)
  right_inv y := Subtype.ext (project_roundtrip q p s hq sc y y.property)
  map_mul' x y := Subtype.ext (map_mul (project q s sc) x.val y.val)

def factorKernel {K H : Type*} [Group K] [Group H] (e : K ≃* H × C₂) :
    H ≃* ((MonoidHom.snd H C₂).comp e.toMonoidHom).ker where
  toFun h := ⟨e.symm (h,1), by change (e (e.symm (h,1))).2 = 1; simp⟩
  invFun x := (e x.val).1
  left_inv h := by simp
  right_inv x := by
    apply Subtype.ext
    apply e.injective
    rw [e.apply_symm_apply]
    exact Prod.ext rfl x.property.symm
  map_mul' h k := by
    apply Subtype.ext
    exact map_mul e.symm (h,1) (k,1)

def sectionOfEquiv {K H : Type*} [Group K] [Group H] (e : K ≃* H × C₂) : C₂ →* K :=
  e.symm.toMonoidHom.comp (MonoidHom.inr H C₂)

lemma sectionOfEquiv_right {K H : Type*} [Group K] [Group H] (e : K ≃* H × C₂) (z : C₂) :
    ((MonoidHom.snd H C₂).comp e.toMonoidHom) (sectionOfEquiv e z) = z := by
  change (e (e.symm (1,z))).2 = z
  simp

lemma sectionOfEquiv_central {K H : Type*} [Group K] [Group H] (e : K ≃* H × C₂) (z : C₂) (k : K) :
    Commute (sectionOfEquiv e z) k := by
  apply e.injective
  change e (e.symm (1,z) * k) = e (k * e.symm (1,z))
  simp only [map_mul, e.apply_symm_apply]
  apply Prod.ext
  · simp
  · simp [mul_comm]

theorem c2_cancel {G H : Type*} [Group G] [Group H] (e : G × C₂ ≃* H × C₂) :
    Nonempty (G ≃* H) := by
  let i := MulEquiv.refl (G × C₂)
  let p := (MonoidHom.snd G C₂).comp i.toMonoidHom
  let q := (MonoidHom.snd H C₂).comp e.toMonoidHom
  obtain ⟨s,hp,hq,hc⟩ := common_section p q (sectionOfEquiv i) (sectionOfEquiv e)
    (sectionOfEquiv_right i) (sectionOfEquiv_right e)
    (sectionOfEquiv_central i) (sectionOfEquiv_central e)
  exact ⟨((factorKernel i).trans (kernelEquiv p q s hp hq hc)).trans (factorKernel e).symm⟩

end Erdos1160.Cancellation

end


section

namespace Erdos1160.Cancellation

open CategoryTheory
open Erdos1160.Tables

abbrev GroupClass := Quotient (isIsomorphicSetoid FiniteGrp.{0})

def withC2 (G : FiniteGrp.{0}) : FiniteGrp.{0} := FiniteGrp.of (G × C₂)

def doubleClass : GroupClass → GroupClass :=
  Quotient.map withC2 (by
    rintro G H ⟨i⟩
    let e : G ≃* H := ((inducedFunctor FiniteGrp.toGrp).mapIso i).groupIsoToMulEquiv
    let f : withC2 G ≃* withC2 H := e.prodCongr (MulEquiv.refl C₂)
    exact ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) f.toGrpIso⟩)

lemma doubleClass_injective : Function.Injective doubleClass := by
  intro x y
  induction x, y using Quotient.inductionOn₂ with
  | _ G H =>
    intro h
    obtain ⟨i⟩ := Quotient.exact (show Quotient.mk _ (withC2 G) = Quotient.mk _ (withC2 H) from h)
    let f : G × C₂ ≃* H × C₂ := ((inducedFunctor FiniteGrp.toGrp).mapIso i).groupIsoToMulEquiv
    obtain ⟨e⟩ := c2_cancel f
    exact Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) e.toGrpIso⟩

lemma doubleClass_maps (n : ℕ) : Set.MapsTo doubleClass (orderClasses n) (orderClasses (n * 2)) := by
  rintro _ ⟨G,hG,rfl⟩
  refine ⟨withC2 G, ?_, rfl⟩
  change Nat.card (G × C₂) = n * 2
  rw [Nat.card_prod, show Nat.card G = n from hG]
  exact congrArg (n * ·) (Nat.card_fin 2)

theorem g_le_g_double (n : ℕ) : g n ≤ g (n * 2) :=
  Set.ncard_le_ncard_of_injOn doubleClass (doubleClass_maps n)
    (Set.injOn_of_injective doubleClass_injective) (orderClasses_finite _)

theorem g_two_pow_mono (m : ℕ) : g (2 ^ m) ≤ g (2 ^ (m + 1)) := by
  simpa only [pow_succ] using g_le_g_double (2 ^ m)

end Erdos1160.Cancellation

end


section

namespace Erdos1160.DirectFactors

open Filter NilpotentCounts

private theorem odd_cost {t : ℕ} (ht : 1000 ≤ t) :
    2^(t*(7*t/11)^2) ≤ g (2^(t-2))^6 := by
  let k := 7*t/11
  have hk : 11*k ≤ 7*t := by dsimp [k]; omega
  have cub : 27*(t*k^2) ≤ 11*t^3 := by
    have h := Nat.mul_le_mul_left t (Nat.mul_le_mul hk hk)
    nlinarith only [h]
  have margin : 11*t^3 + 72*(t-2)^2 ≤ 12*(t-2)^3 := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [show 1000+u-2=998+u by omega]
    ring_nf
    omega
  let r := t-2
  let y := g (2^r)
  have lower := Erdos1160Growth.SharpFamily.higman_lower_all r (by dsimp [r]; omega)
  have raised : (2:ℕ)^(12*r^3) ≤ y^(6*27)*2^(72*r^2) := by
    have p := Nat.pow_le_pow_left lower 6
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at p
    convert p using 2 <;> ring
  have cap : (2:ℕ)^(27*(t*k^2))*2^(72*r^2) ≤ y^(6*27)*2^(72*r^2) := by
    rw [←Nat.pow_add]
    apply le_trans _ raised
    apply Nat.pow_le_pow_right (by decide)
    dsimp [r]
    omega
  apply (Nat.pow_le_pow_iff_left (by decide : 27 ≠ 0)).mp
  change ((2:ℕ)^(t*k^2))^27 ≤ (y^6)^27
  rw [←Nat.pow_mul, ←Nat.pow_mul, Nat.mul_comm (t*k^2)]
  exact Nat.le_of_mul_le_mul_right cap (by positivity)


theorem all_mixed_nilpotent :
    ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2^m), (¬ ∃ k : ℕ, n=2^k) →
      (nilpotentClasses n).ncard ≤ 2^(m-2)*g (2^(m-2)) := by
  refine eventually_atTop.mpr ⟨1000000002, ?_⟩
  intro m hm n hn hmix
  obtain ⟨hpos,hlt⟩ := Finset.mem_Ico.mp hn
  let a := n.factorization 2
  let t := m-a
  have ham : a ≤ m := Nat.factorization_le_of_le_pow hlt.le
  have hsum : a+t=m := by dsimp [t]; omega
  obtain ⟨q,hq⟩ := Nat.ordProj_dvd n 2
  change n = 2^a*q at hq
  have hq' : 2 ≤ q := by
    by_contra! h
    rcases (show q=0 ∨ q=1 by omega) with rfl|rfl
    · simp [hq] at hpos
    · exact hmix ⟨a,by simpa using hq⟩
  have ha : 2^(a+1) ≤ n := by rw [hq,Nat.pow_succ]; exact Nat.mul_le_mul_left _ hq'
  have ha' := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (ha.trans_lt hlt)
  have h := mixed_nilpotent_upper hpos hlt.le
  change (nilpotentClasses n).ncard^6 ≤ g (2^a)^6 * 2^(t*(7*t/11)^2) at h
  by_cases ht : 1000 ≤ t
  · have hxy : (nilpotentClasses n).ncard ≤ g (2^a)*g (2^(t-2)) := by
      apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
      rw [Nat.mul_pow]
      exact h.trans (Nat.mul_le_mul_left _ (odd_cost ht))
    have eq : 2^a*2^(t-2) = 2^(m-2) := by rw [←Nat.pow_add, show a+(t-2)=m-2 by omega]
    exact hxy.trans (eq ▸ product_count (2^a) (2^(t-2)))
  · have ht' : t ≤ 1000 := by omega
    have hk : 7*t/11 ≤ 1000 := by omega
    have exp : t*(7*t/11)^2 ≤ 6*(m-2) := by
      have b := Nat.mul_le_mul ht' (Nat.pow_le_pow_left hk 2)
      omega
    have mono := monotone_nat_of_le_succ Cancellation.g_two_pow_mono
    apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
    apply h.trans
    rw [Nat.mul_pow, ←Nat.pow_mul, Nat.mul_comm (m-2) 6, Nat.mul_comm (2^_)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (mono (show a ≤ m-2 by omega)) 6)
      (Nat.pow_le_pow_right (by decide) exp)

theorem nested_leaf :
    OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H2_R1.H2 := by
  filter_upwards [all_mixed_nilpotent] with m h
  exact fun n hn hmix _ => h n hn hmix


end Erdos1160.DirectFactors

end


theorem child2_solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H2_R1.H2 :=
  Erdos1160.DirectFactors.nested_leaf

end Child2

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1.H2 :=
  OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H2_R1.main
    Child1.child1_solution
    Child2.child2_solution
