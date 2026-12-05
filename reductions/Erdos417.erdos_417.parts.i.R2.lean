import FormalConjectures.ErdosProblems.«417»

/-! Missing totients outside the multiples of four are logarithmically sparse. -/
-- Credit: @LudovicTuncay
namespace OMA.Erd417
open Nat Finset
open scoped Classical

theorem primePower_rep (n : ℕ) (hv : 1 < n.totient) (h4 : ¬4 ∣ n.totient) :
    ∃ p k : ℕ, p.Prime ∧ (p^(k+1)).totient = n.totient := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp at hv
  | prime_pow p k hp =>
    cases k with
    | zero => simp at hv
    | succ k => exact ⟨p,k,hp,rfl⟩
  | coprime a b ha hb hc ia ib =>
    rw [Nat.totient_mul hc] at hv h4 ⊢
    by_cases h : a = 2
    · subst a
      simp only [Nat.totient_two,one_mul] at hv h4 ⊢
      exact ib hv h4
    by_cases h' : b = 2
    · subst b
      simp only [Nat.totient_two,mul_one] at hv h4 ⊢
      exact ia hv h4
    obtain ⟨u,hu⟩ := Nat.totient_even (show 2 < a by omega)
    obtain ⟨w,hw⟩ := Nat.totient_even (show 2 < b by omega)
    exact (h4 ⟨u*w,by rw [hu,hw]; ring⟩).elim

theorem gap_witness {x v : ℕ} (hx : 1 ≤ x) (hv : v ≤ x) (h4 : ¬4 ∣ v)
    (ht : ∃ n : ℕ, n.totient = v) (hm : ∀ n : ℕ, 1 ≤ n → n ≤ x → n.totient ≠ v) :
    ∃ k ≤ Nat.log 2 x, ∃ p : ℕ, p.Prime ∧ (p-1)^(k+1) ≤ x ∧
      x < p^(k+1) ∧ (p^(k+1)).totient = v := by
  obtain ⟨n,rfl⟩ := ht
  have hn : 1 < n.totient := by
    have hz : n.totient ≠ 0 := by intro h; exact h4 (by simp [h])
    have h := hm 1 (by decide) hx
    simp at h
    omega
  obtain ⟨p,k,hp,he⟩ := primePower_rep n hn h4
  have hxlt : x < p^(k+1) := by
    by_contra! h
    exact hm _ (Nat.one_le_pow _ _ hp.pos) h he
  have hp2 := hp.two_le
  have hpp := Nat.totient_prime_pow_succ hp k
  have hpk : p^k ≤ n.totient := by
    rw [← he,hpp]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hk := (Nat.le_log_iff_pow_le (by decide : 1<2) (by omega : x≠0)).mpr
    ((Nat.pow_le_pow_left hp2 k).trans (hpk.trans hv))
  refine ⟨k,hk,p,hp,?_,hxlt,he⟩
  calc (p-1)^(k+1) = (p-1)^k*(p-1) := pow_succ _ _
       _ ≤ p^k*(p-1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le ..) k)
       _ = n.totient := hpp.symm.trans he
       _ ≤ x := hv

theorem missed_card_le_log (x : ℕ) (hx : 1 ≤ x) :
    ((range (x+1)).filter fun v =>
      (¬4 ∣ v) ∧ (∃ n : ℕ, n.totient = v) ∧
        ∀ n : ℕ, 1 ≤ n → n ≤ x → n.totient ≠ v).card ≤ Nat.log 2 x+1 := by
  classical
  let S := (range (x+1)).filter fun v =>
    (¬4 ∣ v) ∧ (∃ n : ℕ, n.totient = v) ∧ ∀ n : ℕ, 1 ≤ n → n ≤ x → n.totient ≠ v
  have H (v) (hv : v ∈ S) := gap_witness hx (show v ≤ x by
    have := mem_range.mp (mem_filter.mp hv).1; omega)
    (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2.1 (mem_filter.mp hv).2.2.2
  let K (v) := if h : v ∈ S then (H v h).choose else 0
  have spec (v) (hv : v ∈ S) : K v ≤ Nat.log 2 x ∧ ∃ p : ℕ, p.Prime ∧
      (p-1)^(K v+1) ≤ x ∧ x < p^(K v+1) ∧ (p^(K v+1)).totient = v := by
    simpa [K,hv] using (H v hv).choose_spec
  change S.card ≤ _
  rw [← card_range (Nat.log 2 x+1)]
  apply card_le_card_of_injOn K
  · intro v hv
    exact mem_range.mpr (by have := (spec v hv).1; omega)
  · intro v hv w hw he
    obtain ⟨p,hp,hpl,hph,hpv⟩ := (spec v hv).2
    obtain ⟨q,hq,hql,hqh,hqv⟩ := (spec w hw).2
    rw [← he] at hql hqh hqv
    have hpq : p = q := by
      rcases lt_trichotomy p q with h|h|h
      · have hb := Nat.pow_le_pow_left (by omega : p ≤ q-1) (K v+1)
        omega
      · exact h
      · have hb := Nat.pow_le_pow_left (by omega : q ≤ p-1) (K v+1)
        omega
    simpa [hpq,← hqv] using hpv.symm

end OMA.Erd417

namespace OMA.R_Erdos417_erdos_417_parts_i_R2
open Nat Set Filter OMA.Erd417
open scoped Topology Classical

/-- Distinct totients seen by input x grow faster than the elementary exponent count. -/
def H1 : Prop :=
  let D (x : ℝ) := totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}
  Tendsto (fun x ↦ ((Nat.log 2 ⌊x⌋₊ : ℝ)+1)/(D x).ncard) atTop (𝓝 0)

/-- Only multiples of four enter the remaining preimage-distribution question. -/
def H2 : Prop :=
  let D (x : ℝ) := totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}
  let V (x : ℝ) := {v : ℕ | v ∈ range totient ∧ (v : ℝ) ≤ x}
  ∃ c : ℝ, Tendsto (fun x ↦ (((V x \ D x) ∩ {v | 4 ∣ v}).ncard : ℝ)/(D x).ncard)
    atTop (𝓝 c)

theorem main : H1 → H2 → type_of% @Erdos417.erdos_417.parts.i := by
  let D (x : ℝ) := totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}
  let V (x : ℝ) := {v : ℕ | v ∈ range totient ∧ (v : ℝ) ≤ x}
  let M (x : ℝ) := V x \ D x
  let A (x : ℝ) := M x ∩ {v | 4 ∣ v}
  let B (x : ℝ) := M x \ A x
  intro small h₂
  obtain ⟨c,hc⟩ := h₂
  change Tendsto (fun x ↦ ((A x).ncard : ℝ)/(D x).ncard) atTop (𝓝 c) at hc
  have fin (x : ℝ) : (V x).Finite :=
    (finite_Iic ⌊x⌋₊).subset fun _ hv ↦ Nat.le_floor hv.2
  have sub (x : ℝ) : D x ⊆ V x := by
    rintro v ⟨n,⟨hn,hx⟩,rfl⟩
    exact ⟨⟨n,rfl⟩, (Nat.cast_le.mpr (totient_le n)).trans hx⟩
  have bound (x : ℝ) (hx : 1 ≤ x) : (B x).ncard ≤ Nat.log 2 ⌊x⌋₊+1 := by
    let T := (Finset.range (⌊x⌋₊+1)).filter fun v => (¬4 ∣ v) ∧ (∃ n : ℕ, n.totient = v) ∧
        ∀ n : ℕ, 1 ≤ n → n ≤ ⌊x⌋₊ → n.totient ≠ v
    have hT : B x ⊆ (T : Set ℕ) := by
      rintro v ⟨hM,hA⟩
      obtain ⟨⟨hv,hxv⟩,hD⟩ := hM
      have hfour : ¬4 ∣ v := by
        intro h
        exact hA ⟨⟨⟨hv,hxv⟩,hD⟩,h⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hxv)),hfour,hv,?_⟩
      intro n hn hnx he
      exact hD ⟨n,⟨hn,(Nat.cast_le.mpr hnx).trans (Nat.floor_le (by linarith))⟩,he⟩
    have h := Set.ncard_le_ncard hT T.finite_toSet
    rw [Set.ncard_coe_finset] at h
    exact h.trans (missed_card_le_log _ (Nat.le_floor (by simpa using hx)))
  have hz : Tendsto (fun x ↦ ((B x).ncard : ℝ)/(D x).ncard) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ small
    · exact Filter.Eventually.of_forall fun x ↦ by positivity
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      exact div_le_div_of_nonneg_right (by exact_mod_cast bound x hx) (by positivity)
  refine ⟨ENNReal.ofReal (1+c),?_⟩
  have lim := ENNReal.tendsto_ofReal (((tendsto_const_nhds (x:=(1:ℝ))).add hc).add hz)
  rw [add_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hdpos : 0 < ((D x).ncard : ℝ) := by
    exact_mod_cast (ncard_pos ((fin x).subset (sub x))).mpr ⟨totient 1,1,⟨by decide,by simpa using hx⟩,rfl⟩
  have htotal : ((V x).ncard : ℝ) = (D x).ncard+(A x).ncard+(B x).ncard := by
    have h₁ : (M x).ncard+(D x).ncard=(V x).ncard := ncard_sdiff_add_ncard_of_subset (sub x) (fin x)
    have h₂ : (B x).ncard+(A x).ncard=(M x).ncard :=
      ncard_sdiff_add_ncard_of_subset inter_subset_left ((fin x).subset sdiff_subset)
    exact_mod_cast (show (V x).ncard = _ by omega)
  change ENNReal.ofReal (1+((A x).ncard:ℝ)/(D x).ncard+((B x).ncard:ℝ)/(D x).ncard) = ((V x).ncard:ENNReal)/(D x).ncard
  rw [← ENNReal.ofReal_natCast (V x).ncard, ← ENNReal.ofReal_natCast (D x).ncard, ← ENNReal.ofReal_div_of_pos hdpos]
  congr 1
  rw [htotal,add_div,add_div,div_self hdpos.ne']

end OMA.R_Erdos417_erdos_417_parts_i_R2
