import OMAReductions.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R1
import Mathlib

/-! # Mixed-characteristic Cohen normalization

We use the coefficient-ring construction and basic power-series lemmas of
@mattdorman's accepted Serre dimension proof (PR #12944, SHA-256
c4b8a81c282ddcbea50c35a7ca015966bfe5abab8cd2d8fa1ef137ed9ea8685b).
The retained source bodies are copied verbatim. The remaining argument is
the mixed-characteristic normalization theorem of Cohen (1946), also
proved in the Stacks Project, Tag 032D, Lemma 10.160.11.
-/

namespace OMA.H3Proof

open IsLocalRing Ideal Module
open scoped Pointwise

section PBasis

variable (k : Type) [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

def Monom (s : Set k) (n : ℕ) : Type :=
  { e : s →₀ ℕ // ∀ b : s, e b < p ^ n }

def monomVal {s : Set k} {n : ℕ} (e : Monom k p s n) : k :=
  e.1.prod (fun b m => (b : k) ^ m)

def pIndep (s : Set k) : Prop :=
  ∀ f : Monom k p s 1 →₀ k,
    f.sum (fun e c => c ^ p * monomVal k p e) = 0 → f = 0

lemma exists_pBasis :
    ∃ B : Set k, pIndep k p B ∧
      ∀ x : k, ∃ f : Monom k p B 1 →₀ k,
        f.sum (fun e c => c ^ p * monomVal k p e) = x := by
  classical
  have hzorn : ∃ B : Set k, Maximal (pIndep k p) B := by
    refine zorn_subset { s : Set k | pIndep k p s } fun c hc hchain => ?_
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    intro f hf
    rcases Set.eq_empty_or_nonempty c with rfl | ⟨s0, hs0⟩
    · ext e
      have he0 : e.1 = 0 := by
        ext u
        exact False.elim (by simpa using u.2)
      have huniq : ∀ e' : Monom k p (⋃₀ (∅ : Set (Set k))) 1, e' = e := fun e' => by
        apply Subtype.ext
        ext u
        exact False.elim (by simpa using u.2)
      have hsum : f.sum (fun e' c => c ^ p * monomVal k p e') = f e ^ p := by
        by_cases hfe : f e = 0
        · have hf0 : f = 0 := by
            ext e'
            rw [huniq e', hfe]
            rfl
          simp [hf0, hp.out.ne_zero]
        · have hsupp : f.support = {e} := by
            ext e'
            simp [huniq e', hfe]
          rw [Finsupp.sum, hsupp, Finset.sum_singleton]
          have hmv : monomVal k p e = 1 := by
            simp [monomVal, he0]
          rw [hmv, mul_one]
      rw [hsum] at hf
      exact eq_zero_of_pow_eq_zero hf
    · let U : Finset (↥(⋃₀ c)) := f.support.biUnion fun e => e.1.support
      have hU' : ∃ s ∈ c, ∀ u ∈ U, (u : k) ∈ s := by
        refine Finset.induction_on U ⟨s0, hs0, by simp⟩ ?_
        intro u U' _ ⟨s1, hs1, hU1⟩
        obtain ⟨s2, hs2, hus2⟩ := Set.mem_sUnion.mp u.2
        rcases hchain.total hs1 hs2 with h12 | h21
        · refine ⟨s2, hs2, fun v hv => ?_⟩
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact hus2
          · exact h12 (hU1 v hv')
        · refine ⟨s1, hs1, fun v hv => ?_⟩
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact h21 hus2
          · exact hU1 v hv'
      obtain ⟨s, hsc, hsU⟩ := hU'
      let emb : Monom k p s 1 → Monom k p (⋃₀ c) 1 := fun e =>
        ⟨e.1.mapDomain (Set.inclusion (Set.subset_sUnion_of_mem hsc)), fun u => by
          by_cases hu : ∃ v : s, (v : k) = (u : k)
          · obtain ⟨v, hv⟩ := hu
            have hu_eq : u = Set.inclusion (Set.subset_sUnion_of_mem hsc) v := Subtype.ext hv.symm
            rw [hu_eq, Finsupp.mapDomain_apply (Set.inclusion_injective _)]
            exact e.2 v
          · have hzero : (e.1.mapDomain (Set.inclusion (Set.subset_sUnion_of_mem hsc))) u = 0 := by
              rw [Finsupp.mapDomain_of_notMem_range]
              rintro ⟨v, hv⟩
              exact hu ⟨v, congrArg Subtype.val hv⟩
            rw [hzero]
            exact pow_pos hp.out.pos 1⟩
      have hemb_inj : Function.Injective emb := by
        intro e1 e2 heq
        apply Subtype.ext
        have hval := congrArg Subtype.val heq
        exact Finsupp.mapDomain_injective (Set.inclusion_injective _) hval
      have hemb_val : ∀ e : Monom k p s 1, monomVal k p (emb e) = monomVal k p e := fun e => by
        simp only [monomVal, emb]
        rw [Finsupp.prod_mapDomain_index_inj (Set.inclusion_injective _)]
      have hsupp_in : ∀ e ∈ f.support, ∃ e' : Monom k p s 1, emb e' = e := by
        intro e he
        let e' : s →₀ ℕ := e.1.comapDomain (Set.inclusion (Set.subset_sUnion_of_mem hsc))
          (Set.inclusion_injective _).injOn
        have he'_lt : ∀ v : s, e' v < p ^ 1 := fun v => by
          simp only [e', Finsupp.comapDomain_apply]
          exact e.2 _
        refine ⟨⟨e', he'_lt⟩, ?_⟩
        apply Subtype.ext
        ext u
        by_cases hu : u ∈ e.1.support
        · have hus : (u : k) ∈ s := hsU u (Finset.mem_biUnion.mpr ⟨e, he, hu⟩)
          have hu_eq : u = Set.inclusion (Set.subset_sUnion_of_mem hsc) ⟨u.1, hus⟩ := rfl
          conv_lhs => rw [hu_eq]
          rw [Finsupp.mapDomain_apply (Set.inclusion_injective _)]
          simp [e']
        · have hu0 : e.1 u = 0 := Finsupp.notMem_support_iff.mp hu
          rw [hu0]
          by_cases hus : (u : k) ∈ s
          · have hu_eq : u = Set.inclusion (Set.subset_sUnion_of_mem hsc) ⟨u.1, hus⟩ := rfl
            conv_lhs => rw [hu_eq]
            rw [Finsupp.mapDomain_apply (Set.inclusion_injective _)]
            simp [e', hu0]
          · rw [Finsupp.mapDomain_of_notMem_range]
            rintro ⟨v, hv⟩
            exact hus (congrArg Subtype.val hv ▸ v.2)
      let g : Monom k p s 1 →₀ k := f.comapDomain emb hemb_inj.injOn
      have hg_sum : g.sum (fun e c => c ^ p * monomVal k p e) =
          f.sum (fun e c => c ^ p * monomVal k p e) := by
        rw [Finsupp.sum, Finsupp.sum]
        refine Finset.sum_bij (fun e _ => emb e) ?_ ?_ ?_ ?_
        · intro e he
          rw [Finsupp.mem_support_iff] at he ⊢
          simpa [g] using he
        · intro e1 _ e2 _ h
          exact hemb_inj h
        · intro e he
          obtain ⟨e', rfl⟩ := hsupp_in e he
          refine ⟨e', ?_, rfl⟩
          rw [Finsupp.mem_support_iff] at he ⊢
          simpa [g] using he
        · intro e _
          simp [g, hemb_val]
      have hg0 : g = 0 := hc hsc g (hg_sum.trans hf)
      ext e
      by_cases he : e ∈ f.support
      · obtain ⟨e', rfl⟩ := hsupp_in e he
        have : g e' = 0 := by simp [hg0]
        simpa [g] using this
      · exact Finsupp.notMem_support_iff.mp he
  obtain ⟨B, hBmax⟩ := hzorn
  have hBindep : pIndep k p B := hBmax.prop
  let Lset : Set k := { x : k | ∃ f : Monom k p B 1 →₀ k,
    f.sum (fun e c => c ^ p * monomVal k p e) = x }
  have hL_zero : (0 : k) ∈ Lset := ⟨0, by simp⟩
  have hL_one : (1 : k) ∈ Lset := by
    let e0 : Monom k p B 1 := ⟨0, fun _ => pow_pos hp.out.pos 1⟩
    refine ⟨Finsupp.single e0 1, ?_⟩
    rw [Finsupp.sum_single_index (by simp [zero_pow hp.out.ne_zero])]
    simp [e0, monomVal]
  have hL_add : ∀ x y, x ∈ Lset → y ∈ Lset → x + y ∈ Lset := by
    rintro x y ⟨fx, rfl⟩ ⟨fy, rfl⟩
    refine ⟨fx + fy, ?_⟩
    rw [Finsupp.sum_add_index']
    · intro e; simp [zero_pow hp.out.ne_zero]
    · intro e a b
      rw [add_pow_char a b, add_mul]
  have hL_neg : ∀ x, x ∈ Lset → -x ∈ Lset := by
    rintro x ⟨fx, rfl⟩
    refine ⟨-fx, ?_⟩
    have hsum : (-fx).sum (fun e c => c ^ p * monomVal k p e) +
        fx.sum (fun e c => c ^ p * monomVal k p e) = 0 := by
      rw [← Finsupp.sum_add_index']
      · simp
      · intro e; simp [zero_pow hp.out.ne_zero]
      · intro e a b; rw [add_pow_char a b, add_mul]
    exact eq_neg_of_add_eq_zero_left hsum
  have hL_mul_term : ∀ (c1 c2 : k) (e1 e2 : Monom k p B 1),
      (c1 ^ p * monomVal k p e1) * (c2 ^ p * monomVal k p e2) ∈ Lset := by
    intro c1 c2 e1 e2
    let e : B →₀ ℕ := e1.1 + e2.1
    let q : B →₀ ℕ := e.mapRange (· / p) (Nat.zero_div p)
    let r : B →₀ ℕ := e.mapRange (· % p) (Nat.zero_mod p)
    have hr_lt : ∀ b : B, r b < p ^ 1 := fun b => by
      simp only [r, Finsupp.mapRange_apply, pow_one]
      exact Nat.mod_lt _ hp.out.pos
    have he_eq : e = p • q + r := by
      ext b
      simp only [q, r, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
      exact (Nat.div_add_mod (e b) p).symm
    let rM : Monom k p B 1 := ⟨r, hr_lt⟩
    let qVal : k := q.prod (fun b m => (b : k) ^ m)
    have hprod_eq : monomVal k p e1 * monomVal k p e2 = qVal ^ p * monomVal k p rM := by
      have h1 : monomVal k p e1 * monomVal k p e2 = e.prod (fun b m => (b : k) ^ m) := by
        simp only [monomVal, e]
        rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      rw [h1, he_eq, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      congr 1
      simp only [qVal, Finsupp.prod]
      have hsupp : (p • q).support = q.support := by
        ext b
        simp [hp.out.ne_zero]
      rw [hsupp, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun b _ => ?_
      simp only [Finsupp.smul_apply, smul_eq_mul]
      rw [mul_comm, pow_mul]
    refine ⟨Finsupp.single rM (c1 * c2 * qVal), ?_⟩
    rw [Finsupp.sum_single_index (by simp [zero_pow hp.out.ne_zero])]
    calc (c1 * c2 * qVal) ^ p * monomVal k p rM
        = c1 ^ p * c2 ^ p * (qVal ^ p * monomVal k p rM) := by ring
      _ = c1 ^ p * c2 ^ p * (monomVal k p e1 * monomVal k p e2) := by rw [hprod_eq]
      _ = (c1 ^ p * monomVal k p e1) * (c2 ^ p * monomVal k p e2) := by ring
  have hsum_mem : ∀ {ι : Type} (s : Finset ι) (g : ι → k),
      (∀ i ∈ s, g i ∈ Lset) → ∑ i ∈ s, g i ∈ Lset := by
    intro ι s g
    refine Finset.induction_on s (fun _ => hL_zero) ?_
    intro a s' ha ih hg
    rw [Finset.sum_insert ha]
    exact hL_add _ _ (hg a (Finset.mem_insert_self a s'))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
  have hL_mul : ∀ x y, x ∈ Lset → y ∈ Lset → x * y ∈ Lset := by
    rintro x y ⟨fx, rfl⟩ ⟨fy, rfl⟩
    rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
    refine hsum_mem fx.support _ fun e1 _ => ?_
    rw [Finset.mul_sum]
    exact hsum_mem fy.support _ fun e2 _ => hL_mul_term _ _ e1 e2
  have hL_pow_mul : ∀ (c : k) {x : k}, x ∈ Lset → c ^ p * x ∈ Lset := by
    rintro c x ⟨fx, rfl⟩
    refine ⟨c • fx, ?_⟩
    rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    by_cases hc : c = 0
    · simp [hc, zero_pow hp.out.ne_zero]
    · have hsupp : (c • fx).support = fx.support := by
        ext e
        simp [hc]
      rw [hsupp]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp [mul_pow, mul_assoc]
  have hL_pow : ∀ {x : k}, x ∈ Lset → ∀ m : ℕ, x ^ m ∈ Lset := by
    intro x hx m
    induction m with
    | zero => simpa using hL_one
    | succ m ih => rw [pow_succ]; exact hL_mul _ _ ih hx
  have hL_inv : ∀ x, x ∈ Lset → x⁻¹ ∈ Lset := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0, hL_zero]
    · have heq : (x⁻¹) ^ p * x ^ (p - 1) = x⁻¹ := by
        have hp1 : 1 ≤ p := hp.out.one_le
        calc (x⁻¹) ^ p * x ^ (p - 1)
            = x⁻¹ * (x⁻¹) ^ (p - 1) * x ^ (p - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hp1]
          _ = x⁻¹ * ((x⁻¹ * x) ^ (p - 1)) := by rw [mul_assoc, ← mul_pow]
          _ = x⁻¹ := by rw [inv_mul_cancel₀ hx0, one_pow, mul_one]
      rw [← heq]
      exact hL_pow_mul x⁻¹ (hL_pow hx (p - 1))
  let L : Subfield k :=
    { carrier := Lset
      zero_mem' := hL_zero
      one_mem' := hL_one
      add_mem' := fun hx hy => hL_add _ _ hx hy
      neg_mem' := fun hx => hL_neg _ hx
      mul_mem' := fun hx hy => hL_mul _ _ hx hy
      inv_mem' := fun {_} hx => hL_inv _ hx }
  refine ⟨B, hBindep, fun a => ?_⟩
  by_contra ha_not
  have ha_notL : a ∉ L := ha_not
  have ha_notB : a ∉ B := by
    intro haB
    apply ha_notL
    let e : Monom k p B 1 := ⟨Finsupp.single ⟨a, haB⟩ 1, fun b => by
      by_cases h : b = ⟨a, haB⟩
      · subst h; simp [hp.out.one_lt]
      · simp [Finsupp.single_eq_of_ne h, hp.out.pos]⟩
    refine ⟨Finsupp.single e 1, ?_⟩
    rw [Finsupp.sum_single_index (by simp [zero_pow hp.out.ne_zero])]
    simp [e, monomVal, Finsupp.prod_single_index]
  have ha_pow_mem : a ^ p ∈ L := by
    show a ^ p ∈ Lset
    have : a ^ p * (1 : k) ∈ Lset := hL_pow_mul a hL_one
    simpa using this
  have hlin_a : ∀ g : Fin p → L, (∑ i : Fin p, (g i : k) * a ^ (i : ℕ)) = 0 → ∀ i, g i = 0 := by
    intro g hg
    by_contra hne
    push Not at hne
    let P : Polynomial L := ∑ i : Fin p, Polynomial.C (g i) * Polynomial.X ^ (i : ℕ)
    have hP_coeff : ∀ i : Fin p, P.coeff (i : ℕ) = g i := fun i => by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
        simp [this]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hP_ne : P ≠ 0 := by
      obtain ⟨i, hi⟩ := hne
      intro h0
      have := hP_coeff i
      rw [h0, Polynomial.coeff_zero] at this
      exact hi this.symm
    have hP_deg : P.natDegree < p := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      change Finset.univ.sup (fun i : Fin p => (Polynomial.C (g i) * Polynomial.X ^ (i : ℕ)).natDegree) < p
      rw [Finset.sup_lt_iff hp.out.pos]
      intro i _
      exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) i.2
    have hP_eval : Polynomial.aeval a P = 0 := by
      simp only [P, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      exact hg
    have ha_int : IsIntegral L a := by
      refine ⟨Polynomial.X ^ p - Polynomial.C ⟨a ^ p, ha_pow_mem⟩, ?_, ?_⟩
      · exact Polynomial.monic_X_pow_sub_C _ hp.out.ne_zero
      · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
        exact sub_self (a ^ p)
    let μ : Polynomial L := minpoly L a
    have hμ_monic : μ.Monic := minpoly.monic ha_int
    have hμ_dvd_P : μ ∣ P := minpoly.dvd L a hP_eval
    have hμ_deg_lt : μ.natDegree < p :=
      lt_of_le_of_lt (Polynomial.natDegree_le_of_dvd hμ_dvd_P hP_ne) hP_deg
    have hμ_dvd_Xp : μ ∣ Polynomial.X ^ p - Polynomial.C ⟨a ^ p, ha_pow_mem⟩ :=
      minpoly.dvd L a (by
        rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        exact sub_self (a ^ p))
    have hμ_map_dvd : μ.map (algebraMap L k) ∣ (Polynomial.X - Polynomial.C a) ^ p := by
      have h1 := Polynomial.map_dvd (algebraMap L k) hμ_dvd_Xp
      have h2 : (Polynomial.X ^ p - Polynomial.C ⟨a ^ p, ha_pow_mem⟩ : Polynomial L).map
          (algebraMap L k) = (Polynomial.X - Polynomial.C a) ^ p := by
        rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
        change Polynomial.X ^ p - Polynomial.C (a ^ p) = (Polynomial.X - Polynomial.C a) ^ p
        rw [sub_pow_char, map_pow]
      exact h2 ▸ h1
    have hμ_deg_pos : 0 < μ.natDegree := minpoly.natDegree_pos ha_int
    have hXsub_prime : Prime (Polynomial.X - Polynomial.C a : Polynomial k) :=
      (Polynomial.irreducible_X_sub_C a).prime
    obtain ⟨m, hm_le, hassoc⟩ := (dvd_prime_pow hXsub_prime p).mp hμ_map_dvd
    have hμ_map_monic : (μ.map (algebraMap L k)).Monic := hμ_monic.map _
    have hpow_monic : ((Polynomial.X - Polynomial.C a : Polynomial k) ^ m).Monic :=
      (Polynomial.monic_X_sub_C a).pow m
    have hμ_map_eq : μ.map (algebraMap L k) = (Polynomial.X - Polynomial.C a) ^ m :=
      Polynomial.eq_of_monic_of_associated hμ_map_monic hpow_monic hassoc
    have hm_eq : m = μ.natDegree := by
      have hdeg := congrArg Polynomial.natDegree hμ_map_eq
      rw [hμ_monic.natDegree_map, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hdeg
      exact hdeg.symm
    have hm_pos : 0 < m := hm_eq ▸ hμ_deg_pos
    have hm_lt : m < p := hm_eq ▸ hμ_deg_lt
    have hcoeff : ((Polynomial.X - Polynomial.C a : Polynomial k) ^ m).coeff (m - 1) =
        -(m : k) * a := by
      rw [sub_eq_add_neg, add_pow, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single (m - 1)]
      · have h1 : m - (m - 1) = 1 := by omega
        rw [h1, pow_one, ← Polynomial.C_neg, Polynomial.coeff_mul_natCast,
          Polynomial.coeff_mul_C, Polynomial.coeff_X_pow_self]
        have hchoose : m.choose (m - 1) = m := by
          rw [← Nat.choose_symm (by omega), h1, Nat.choose_one_right]
        rw [hchoose]
        ring
      · intro j hj hne_j
        rw [Finset.mem_range] at hj
        rw [← Polynomial.C_neg, ← map_pow, Polynomial.coeff_mul_natCast,
          Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, if_neg (Ne.symm hne_j)]
        simp
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hcoeff_L : (μ.coeff (m - 1) : k) = -(m : k) * a := by
      rw [← hcoeff, ← hμ_map_eq, Polynomial.coeff_map]
      rfl
    have hm_ne0 : (m : k) ≠ 0 := by
      intro h0
      have hdvd : p ∣ m := (CharP.cast_eq_zero_iff k p m).mp h0
      have hle : p ≤ m := Nat.le_of_dvd hm_pos hdvd
      omega
    have ha_eq : a = -((m : k)⁻¹ * (μ.coeff (m - 1) : k)) := by
      rw [hcoeff_L]
      field_simp [hm_ne0]
    have haL : a ∈ L := by
      rw [ha_eq]
      exact L.neg_mem (L.mul_mem (L.inv_mem (natCast_mem L m)) (μ.coeff (m - 1)).2)
    exact ha_notL haL
  have hins : pIndep k p (insert a B) := by
    intro f hf
    let aIns : ↥(insert a B) := ⟨a, Set.mem_insert a B⟩
    let split : Monom k p (insert a B) 1 → Fin p × Monom k p B 1 := fun e =>
      (⟨e.1 aIns, by simpa using e.2 aIns⟩,
       ⟨e.1.comapDomain (Set.inclusion (Set.subset_insert a B)) (Set.inclusion_injective _).injOn,
        fun b => by
          simp only [Finsupp.comapDomain_apply]
          exact e.2 _⟩)
    have hsplit_inj : Function.Injective split := by
      intro e1 e2 h
      have h1 : e1.1 aIns = e2.1 aIns := congrArg (fun x => x.1.1) h
      have h2 : ∀ b : B, e1.1 ⟨b.1, Set.mem_insert_of_mem a b.2⟩ =
          e2.1 ⟨b.1, Set.mem_insert_of_mem a b.2⟩ := fun b => by
        have := congrArg (fun x => x.2.1 b) h
        simpa [split] using this
      apply Subtype.ext
      ext u
      rcases Set.mem_insert_iff.mp u.2 with hu | hu
      · have : u = aIns := Subtype.ext hu
        rw [this, h1]
      · exact h2 ⟨u.1, hu⟩
    have hsplit_val : ∀ e : Monom k p (insert a B) 1,
        monomVal k p e = monomVal k p (split e).2 * a ^ ((split e).1 : ℕ) := fun e => by
      simp only [monomVal, split]
      have hsupp : (e.1.comapDomain (Set.inclusion (Set.subset_insert a B))
          (Set.inclusion_injective _).injOn).prod (fun b m => (b : k) ^ m) * a ^ e.1 aIns =
          e.1.prod (fun u m => (u : k) ^ m) := by
        rw [Finsupp.prod, Finsupp.prod]
        by_cases ha0 : e.1 aIns = 0
        · rw [ha0, pow_zero, mul_one]
          refine Finset.prod_bij (fun b _ => Set.inclusion (Set.subset_insert a B) b) ?_ ?_ ?_ ?_
          · intro b hb
            rw [Finsupp.mem_support_iff] at hb ⊢
            simpa using hb
          · intro b1 _ b2 _ h
            exact Set.inclusion_injective _ h
          · intro u hu
            have hne : u ≠ aIns := fun h => by
              rw [Finsupp.mem_support_iff, h] at hu
              exact hu ha0
            have huB : u.1 ∈ B := (Set.mem_insert_iff.mp u.2).resolve_left fun h => hne (Subtype.ext h)
            refine ⟨⟨u.1, huB⟩, ?_, rfl⟩
            rw [Finsupp.mem_support_iff] at hu ⊢
            simpa using hu
          · intro b _; rfl
        · have hmem : aIns ∈ e.1.support := Finsupp.mem_support_iff.mpr ha0
          rw [← Finset.prod_erase_mul e.1.support _ hmem]
          congr 1
          refine Finset.prod_bij (fun b _ => Set.inclusion (Set.subset_insert a B) b) ?_ ?_ ?_ ?_
          · intro b hb
            rw [Finset.mem_erase, Finsupp.mem_support_iff]
            refine ⟨fun h => ha_notB (by
              have hv : b.1 = a := congrArg Subtype.val h
              exact hv ▸ b.2), ?_⟩
            rw [Finsupp.mem_support_iff] at hb
            simpa using hb
          · intro b1 _ b2 _ h
            exact Set.inclusion_injective _ h
          · intro u hu
            rw [Finset.mem_erase, Finsupp.mem_support_iff] at hu
            have huB : u.1 ∈ B := (Set.mem_insert_iff.mp u.2).resolve_left fun h => hu.1 (Subtype.ext h)
            refine ⟨⟨u.1, huB⟩, ?_, rfl⟩
            rw [Finsupp.mem_support_iff]
            simpa using hu.2
          · intro b _; rfl
      exact hsupp.symm
    let fiber : Fin p → Monom k p B 1 →₀ k := fun i =>
      f.sum fun e c => if (split e).1 = i then Finsupp.single (split e).2 c else 0
    have hfiber_val : ∀ i : Fin p,
        (fiber i).sum (fun e' c => c ^ p * monomVal k p e') =
        f.sum (fun e c => if (split e).1 = i then c ^ p * monomVal k p (split e).2 else 0) := by
      intro i
      dsimp only [fiber]
      rw [Finsupp.sum_sum_index]
      · refine Finsupp.sum_congr fun e _ => ?_
        split_ifs
        · rw [Finsupp.sum_single_index (by simp [zero_pow hp.out.ne_zero])]
        · simp
      · intro e'; simp [zero_pow hp.out.ne_zero]
      · intro e' c1 c2; rw [add_pow_char c1 c2, add_mul]
    have hsum_eq : ∑ i : Fin p, ((fiber i).sum (fun e' c => c ^ p * monomVal k p e')) * a ^ (i : ℕ) =
        f.sum (fun e c => c ^ p * monomVal k p e) := by
      simp_rw [hfiber_val, Finsupp.sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_eq_single (split e).1]
      · simp [hsplit_val e, mul_assoc]
      · intro i _ hi
        simp [Ne.symm hi]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    let gL : Fin p → L := fun i => ⟨(fiber i).sum (fun e' c => c ^ p * monomVal k p e'), ⟨fiber i, rfl⟩⟩
    have hgL_sum : ∑ i : Fin p, (gL i : k) * a ^ (i : ℕ) = 0 := hsum_eq.trans hf
    have hgL_zero : ∀ i : Fin p, gL i = 0 := hlin_a gL hgL_sum
    have hfiber_zero : ∀ i : Fin p, fiber i = 0 := fun i =>
      hBindep (fiber i) (congrArg Subtype.val (hgL_zero i))
    ext e
    have hfe : fiber (split e).1 (split e).2 = f e := by
      dsimp only [fiber]
      rw [Finsupp.sum_apply, Finsupp.sum]
      by_cases hmem : e ∈ f.support
      · rw [Finset.sum_eq_single e]
        · simp
        · intro e' _ hne
          split_ifs with h1
          · rw [Finsupp.single_apply, if_neg]
            intro h2
            exact hne (hsplit_inj (Prod.ext h1 h2))
          · rfl
        · intro h; exact absurd hmem h
      · have hf0 : f e = 0 := Finsupp.notMem_support_iff.mp hmem
        rw [hf0]
        refine Finset.sum_eq_zero fun e' he' => ?_
        have hne : e' ≠ e := fun h => hmem (h ▸ he')
        split_ifs with h1
        · rw [Finsupp.single_apply, if_neg]
          intro h2
          exact hne (hsplit_inj (Prod.ext h1 h2))
        · rfl
    rw [← hfe, hfiber_zero]
    rfl
  have hsub : insert a B ⊆ B := hBmax.le_of_ge hins (Set.subset_insert a B)
  exact ha_notB (hsub (Set.mem_insert a B))

lemma pBasis_pow_repr {B : Set k} (hBindep : pIndep k p B)
    (hBspan : ∀ x : k, ∃ f : Monom k p B 1 →₀ k,
      f.sum (fun e c => c ^ p * monomVal k p e) = x) :
    ∀ n : ℕ,
      (∀ f : Monom k p B n →₀ k,
        f.sum (fun e c => c ^ (p ^ n) * monomVal k p e) = 0 → f = 0) ∧
      (∀ x : k, ∃ f : Monom k p B n →₀ k,
        f.sum (fun e c => c ^ (p ^ n) * monomVal k p e) = x) := by
  classical
  intro n
  induction n with
  | zero =>
    constructor
    · intro f hf
      ext e
      have he0 : e.1 = 0 := by
        ext b
        have := e.2 b
        simp at this
        exact this
      have huniq : ∀ e' : Monom k p B 0, e' = e := fun e' => by
        apply Subtype.ext
        ext b
        have h1 := e'.2 b
        have h2 := e.2 b
        simp at h1 h2
        omega
      have hsum : f.sum (fun e' c => c ^ (p ^ 0) * monomVal k p e') = f e := by
        by_cases hfe : f e = 0
        · have hf0 : f = 0 := by ext e'; rw [huniq e', hfe]; rfl
          simp [hf0]
        · have hsupp : f.support = {e} := by ext e'; simp [huniq e', hfe]
          rw [Finsupp.sum, hsupp, Finset.sum_singleton]
          simp [monomVal, he0]
      exact hsum.symm.trans hf
    · intro x
      let e0 : Monom k p B 0 := ⟨0, fun _ => by simp⟩
      refine ⟨Finsupp.single e0 x, ?_⟩
      rw [Finsupp.sum_single_index (by simp)]
      simp [e0, monomVal]
  | succ n ih =>
    let decomp : Monom k p B (n + 1) → Monom k p B 1 × Monom k p B n := fun e =>
      (⟨e.1.mapRange (· % p) (Nat.zero_mod p), fun b => by
          simp only [Finsupp.mapRange_apply, pow_one]
          exact Nat.mod_lt _ hp.out.pos⟩,
       ⟨e.1.mapRange (· / p) (Nat.zero_div p), fun b => by
          simp only [Finsupp.mapRange_apply]
          exact Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using e.2 b)⟩)
    let recomp : Monom k p B 1 × Monom k p B n → Monom k p B (n + 1) := fun ⟨r, q⟩ =>
      ⟨r.1 + p • q.1, fun b => by
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        have hr : r.1 b < p := by simpa using r.2 b
        have hq : q.1 b < p ^ n := q.2 b
        calc r.1 b + p * q.1 b
            < p + p * q.1 b := Nat.add_lt_add_right hr _
          _ = p * (q.1 b + 1) := by ring
          _ ≤ p * p ^ n := Nat.mul_le_mul_left p hq
          _ = p ^ (n + 1) := (pow_succ' p n).symm⟩
    have hlr : ∀ e, recomp (decomp e) = e := fun e => by
      apply Subtype.ext
      ext b
      simp only [decomp, recomp, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.mapRange_apply, smul_eq_mul]
      rw [add_comm]
      exact Nat.div_add_mod (e.1 b) p
    have hval_recomp : ∀ r q, monomVal k p (recomp (r, q)) =
        monomVal k p r * (monomVal k p q) ^ p := fun r q => by
      simp only [monomVal, recomp]
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      congr 1
      simp only [Finsupp.prod]
      have hsupp : (p • q.1).support = q.1.support := by
        ext b; simp [hp.out.ne_zero]
      rw [hsupp, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun b _ => ?_
      simp only [Finsupp.smul_apply, smul_eq_mul]
      rw [mul_comm, pow_mul]
    constructor
    · intro f hf
      let fiber : Monom k p B 1 → Monom k p B n →₀ k := fun r =>
        f.sum fun e c => if (decomp e).1 = r then Finsupp.single (decomp e).2 c else 0
      let outer : Monom k p B 1 →₀ k :=
        f.sum fun e c => Finsupp.single (decomp e).1 (c ^ (p ^ n) * monomVal k p (decomp e).2)
      have houter_eq : ∀ r : Monom k p B 1,
          outer r = (fiber r).sum (fun q c => c ^ (p ^ n) * monomVal k p q) := fun r => by
        dsimp only [outer, fiber]
        rw [Finsupp.sum_apply, Finsupp.sum_sum_index]
        · refine Finsupp.sum_congr fun e _ => ?_
          split_ifs with h
          · subst h
            rw [Finsupp.single_eq_same,
              Finsupp.sum_single_index (by simp [zero_pow (pow_ne_zero n hp.out.ne_zero)])]
          · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.sum_zero_index]
        · intro q; simp [zero_pow (pow_ne_zero n hp.out.ne_zero)]
        · intro q c1 c2; rw [add_pow_char_pow c1 c2, add_mul]
      have houter_sum : outer.sum (fun r c => c ^ p * monomVal k p r) =
          f.sum (fun e c => c ^ (p ^ (n + 1)) * monomVal k p e) := by
        dsimp only [outer]
        rw [Finsupp.sum_sum_index]
        · refine Finsupp.sum_congr fun e _ => ?_
          rw [Finsupp.sum_single_index (by simp [zero_pow hp.out.ne_zero])]
          have hmv : monomVal k p e = monomVal k p (decomp e).1 * (monomVal k p (decomp e).2) ^ p := by
            conv_lhs => rw [← hlr e]
            exact hval_recomp _ _
          rw [hmv, mul_pow, ← pow_mul, ← pow_succ]
          ring
        · intro r; simp [zero_pow hp.out.ne_zero]
        · intro r c1 c2; rw [add_pow_char c1 c2, add_mul]
      have houter0 : outer = 0 := hBindep outer (houter_sum.trans hf)
      have hfiber0 : ∀ r, fiber r = 0 := fun r => by
        refine ih.1 (fiber r) ?_
        rw [← houter_eq r, houter0]
        rfl
      ext e
      have hfe : fiber (decomp e).1 (decomp e).2 = f e := by
        dsimp only [fiber]
        rw [Finsupp.sum_apply, Finsupp.sum]
        by_cases hmem : e ∈ f.support
        · rw [Finset.sum_eq_single e]
          · simp
          · intro e' _ hne
            split_ifs with h1
            · rw [Finsupp.single_apply, if_neg]
              intro h2
              exact hne (by rw [← hlr e', ← hlr e, Prod.ext h1 h2])
            · rfl
          · intro h; exact absurd hmem h
        · have hf0 : f e = 0 := Finsupp.notMem_support_iff.mp hmem
          rw [hf0]
          refine Finset.sum_eq_zero fun e' he' => ?_
          have hne : e' ≠ e := fun h => hmem (h ▸ he')
          split_ifs with h1
          · rw [Finsupp.single_apply, if_neg]
            intro h2
            exact hne (by rw [← hlr e', ← hlr e, Prod.ext h1 h2])
          · rfl
      rw [← hfe, hfiber0]
      rfl
    · intro x
      obtain ⟨g, hg⟩ := hBspan x
      let h : Monom k p B 1 → Monom k p B n →₀ k := fun r => (ih.2 (g r)).choose
      have hh : ∀ r, (h r).sum (fun q c => c ^ (p ^ n) * monomVal k p q) = g r :=
        fun r => (ih.2 (g r)).choose_spec
      let f : Monom k p B (n + 1) →₀ k :=
        g.sum fun r _ => (h r).sum fun q c => Finsupp.single (recomp (r, q)) c
      refine ⟨f, ?_⟩
      dsimp only [f]
      rw [Finsupp.sum_sum_index]
      · have hstep : ∀ r ∈ g.support,
            ((h r).sum fun q c => Finsupp.single (recomp (r, q)) c).sum
              (fun e c => c ^ (p ^ (n + 1)) * monomVal k p e) =
            (g r) ^ p * monomVal k p r := fun r _ => by
          rw [Finsupp.sum_sum_index]
          · calc (h r).sum (fun q c =>
                  (Finsupp.single (recomp (r, q)) c).sum
                    (fun e c' => c' ^ (p ^ (n + 1)) * monomVal k p e))
                = (h r).sum (fun q c =>
                    (c ^ (p ^ n) * monomVal k p q) ^ p * monomVal k p r) := by
                  refine Finsupp.sum_congr fun q _ => ?_
                  rw [Finsupp.sum_single_index (by simp [zero_pow (pow_ne_zero (n + 1) hp.out.ne_zero)])]
                  rw [hval_recomp r q, mul_pow, ← pow_mul, ← pow_succ]
                  ring
              _ = ((h r).sum (fun q c => c ^ (p ^ n) * monomVal k p q)) ^ p * monomVal k p r := by
                  rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_mul]
                  congr 1
                  exact (map_sum (frobenius k p) _ _).symm
              _ = (g r) ^ p * monomVal k p r := by rw [hh r]
          · intro e; simp [zero_pow (pow_ne_zero (n + 1) hp.out.ne_zero)]
          · intro e c1 c2; rw [add_pow_char_pow c1 c2, add_mul]
        rw [Finsupp.sum, Finset.sum_congr rfl hstep]
        exact hg
      · intro e; simp [zero_pow (pow_ne_zero (n + 1) hp.out.ne_zero)]
      · intro e c1 c2; rw [add_pow_char_pow c1 c2, add_mul]

end PBasis

section CohenRingConstruction

variable (k : Type) [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
variable (B : Set k)

abbrev PerfK : Type := PerfectClosure k p

abbrev WittK : Type := WittVector p (PerfK k p)

def iotaK : k →+* PerfK k p := PerfectClosure.of k p

lemma iotaK_injective : Function.Injective (iotaK k p) :=
  RingHom.injective (iotaK k p)

noncomputable def frobRingHom : ℕ → WittK k p →+* WittK k p
  | 0 => RingHom.id _
  | n + 1 => WittVector.frobenius.comp (frobRingHom n)

lemma frobRingHom_coeff (n : ℕ) (w : WittK k p) (i : ℕ) :
    (frobRingHom k p n w).coeff i = (w.coeff i) ^ (p ^ n) := by
  induction n with
  | zero => simp [frobRingHom]
  | succ n ih =>
    simp only [frobRingHom, RingHom.comp_apply, WittVector.coeff_frobenius_charP, ih,
      ← pow_mul, ← pow_succ]

noncomputable def Fpow (n : ℕ) : WittVector p k →+* WittK k p :=
  (frobRingHom k p n).comp (WittVector.map (iotaK k p))

lemma Fpow_coeff (n : ℕ) (z : WittVector p k) (i : ℕ) :
    (Fpow k p n z).coeff i = iotaK k p ((z.coeff i) ^ (p ^ n)) := by
  simp only [Fpow, RingHom.comp_apply, frobRingHom_coeff, WittVector.map_coeff, map_pow]

lemma Fpow_succ_eq (n : ℕ) (z : WittVector p k) :
    Fpow k p (n + 1) z = Fpow k p n (WittVector.frobenius z) := by
  ext i
  rw [Fpow_coeff, Fpow_coeff, WittVector.coeff_frobenius_charP, ← pow_mul, ← pow_succ']

lemma Fpow_succ_verschiebung (n : ℕ) (z : WittVector p k) :
    Fpow k p (n + 1) (WittVector.verschiebung z) = (p : WittK k p) * Fpow k p n z := by
  have h1 : WittVector.frobenius (WittVector.map (iotaK k p) (WittVector.verschiebung z)) =
      (p : WittK k p) * WittVector.map (iotaK k p) z := by
    rw [WittVector.map_verschiebung, WittVector.frobenius_verschiebung, mul_comm]
  have hcomm : ∀ m (w : WittK k p),
      frobRingHom k p (m + 1) w = frobRingHom k p m (WittVector.frobenius w) := by
    intro m
    induction m with
    | zero => intro w; rfl
    | succ m ih =>
      intro w
      change WittVector.frobenius (frobRingHom k p (m + 1) w) =
        WittVector.frobenius (frobRingHom k p m (WittVector.frobenius w))
      rw [ih w]
  calc Fpow k p (n + 1) (WittVector.verschiebung z)
      = frobRingHom k p n (WittVector.frobenius (WittVector.map (iotaK k p) (WittVector.verschiebung z))) :=
        hcomm n _
    _ = frobRingHom k p n ((p : WittK k p) * WittVector.map (iotaK k p) z) := by rw [h1]
    _ = (p : WittK k p) * Fpow k p n z := by
        rw [map_mul, map_natCast]
        rfl

noncomputable def teichB (b : B) : WittK k p :=
  WittVector.teichmuller p (iotaK k p b.1)

noncomputable def tMonom (e : B →₀ ℕ) : WittK k p :=
  e.prod (fun b m => teichB k p B b ^ m)

lemma tMonom_zero : tMonom k p B 0 = 1 := by
  simp [tMonom]

lemma tMonom_add (e1 e2 : B →₀ ℕ) :
    tMonom k p B (e1 + e2) = tMonom k p B e1 * tMonom k p B e2 := by
  simp only [tMonom]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma tMonom_coeff_zero (e : B →₀ ℕ) :
    (tMonom k p B e).coeff 0 = iotaK k p (e.prod (fun b m => (b : k) ^ m)) := by
  change WittVector.constantCoeff (tMonom k p B e) = _
  simp only [tMonom, Finsupp.prod, map_prod, map_pow]
  refine Finset.prod_congr rfl fun b _ => ?_
  rfl

lemma tMonom_pow_mul (n : ℕ) (q : B →₀ ℕ) :
    tMonom k p B ((p ^ n) • q) = Fpow k p n (q.prod (fun b m => WittVector.teichmuller p (b : k) ^ m)) := by
  classical
  have h1 : tMonom k p B ((p ^ n) • q) = (tMonom k p B q) ^ (p ^ n) := by
    simp only [tMonom, Finsupp.prod]
    have hsupp : ((p ^ n) • q).support = q.support := by
      ext b
      simp only [Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero,
        pow_ne_zero n hp.out.ne_zero, false_or]
    rw [hsupp, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun b _ => ?_
    simp only [Finsupp.smul_apply, smul_eq_mul]
    rw [mul_comm, pow_mul]
  rw [h1]
  have hteich : ∀ a : k, Fpow k p n (WittVector.teichmuller p a) =
      WittVector.teichmuller p (iotaK k p a) ^ (p ^ n) := fun a => by
    ext i
    rw [Fpow_coeff, ← map_pow (WittVector.teichmuller p)]
    cases i with
    | zero =>
      rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, map_pow]
    | succ i =>
      rw [WittVector.teichmuller_coeff_pos p a (i + 1) (Nat.succ_pos i),
        zero_pow (pow_ne_zero n hp.out.ne_zero), map_zero,
        WittVector.teichmuller_coeff_pos p _ (i + 1) (Nat.succ_pos i)]
  simp only [tMonom, Finsupp.prod, map_prod, map_pow, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [hteich b.1, ← pow_mul, mul_comm, pow_mul]
  rfl

noncomputable def SSub (n : ℕ) : Subring (WittK k p) :=
  Subring.closure (Set.range (teichB k p B) ∪ Set.range (Fpow k p n))

lemma SSub_antitone : Antitone (SSub k p B) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [SSub, Subring.closure_le]
  rintro x (⟨b, rfl⟩ | ⟨z, rfl⟩)
  · exact Subring.subset_closure (Or.inl ⟨b, rfl⟩)
  · rw [Fpow_succ_eq]
    exact Subring.subset_closure (Or.inr ⟨WittVector.frobenius z, rfl⟩)

lemma mem_SSub_iff_exists_sum (n : ℕ) (x : WittK k p) :
    x ∈ SSub k p B n ↔
      ∃ f : Monom k p B n →₀ WittVector p k,
        x = f.sum (fun e z => Fpow k p n z * tMonom k p B e.1) := by
  classical
  constructor
  · intro hx
    let T : Subring (WittK k p) :=
      { carrier := { y | ∃ f : Monom k p B n →₀ WittVector p k,
          y = f.sum (fun e z => Fpow k p n z * tMonom k p B e.1) }
        zero_mem' := ⟨0, by simp⟩
        one_mem' := by
          let e0 : Monom k p B n := ⟨0, fun _ => pow_pos hp.out.pos n⟩
          refine ⟨Finsupp.single e0 1, ?_⟩
          rw [Finsupp.sum_single_index (by simp)]
          simp [e0, tMonom_zero]
        add_mem' := by
          rintro _ _ ⟨f1, rfl⟩ ⟨f2, rfl⟩
          refine ⟨f1 + f2, ?_⟩
          rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])]
        neg_mem' := by
          rintro _ ⟨f, rfl⟩
          refine ⟨-f, ?_⟩
          have hsum : (-f).sum (fun e z => Fpow k p n z * tMonom k p B e.1) +
              f.sum (fun e z => Fpow k p n z * tMonom k p B e.1) = 0 := by
            rw [← Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])]
            simp
          exact eq_neg_of_add_eq_zero_left hsum |>.symm
        mul_mem' := by
          have hterm : ∀ (z1 z2 : WittVector p k) (e1 e2 : Monom k p B n),
              ∃ f : Monom k p B n →₀ WittVector p k,
                (Fpow k p n z1 * tMonom k p B e1.1) * (Fpow k p n z2 * tMonom k p B e2.1) =
                f.sum (fun e z => Fpow k p n z * tMonom k p B e.1) := by
            intro z1 z2 e1 e2
            let e : B →₀ ℕ := e1.1 + e2.1
            let q : B →₀ ℕ := e.mapRange (· / p ^ n) (Nat.zero_div _)
            let r : B →₀ ℕ := e.mapRange (· % p ^ n) (Nat.zero_mod _)
            have hr_lt : ∀ b : B, r b < p ^ n := fun b => by
              simp only [r, Finsupp.mapRange_apply]
              exact Nat.mod_lt _ (pow_pos hp.out.pos n)
            have he_eq : e1.1 + e2.1 = (p ^ n) • q + r := by
              ext b
              simp only [e, q, r, Finsupp.add_apply, Finsupp.smul_apply,
                Finsupp.mapRange_apply, smul_eq_mul]
              exact (Nat.div_add_mod (e1.1 b + e2.1 b) (p ^ n)).symm
            let rM : Monom k p B n := ⟨r, hr_lt⟩
            let qW : WittVector p k := q.prod (fun b m => WittVector.teichmuller p (b : k) ^ m)
            refine ⟨Finsupp.single rM (z1 * z2 * qW), ?_⟩
            rw [Finsupp.sum_single_index (by simp)]
            have ht : tMonom k p B e1.1 * tMonom k p B e2.1 = Fpow k p n qW * tMonom k p B r := by
              rw [← tMonom_add, he_eq, tMonom_add, tMonom_pow_mul]
            calc (Fpow k p n z1 * tMonom k p B e1.1) * (Fpow k p n z2 * tMonom k p B e2.1)
                = Fpow k p n z1 * Fpow k p n z2 * (tMonom k p B e1.1 * tMonom k p B e2.1) := by ring
              _ = Fpow k p n z1 * Fpow k p n z2 * (Fpow k p n qW * tMonom k p B r) := by rw [ht]
              _ = Fpow k p n (z1 * z2 * qW) * tMonom k p B rM.1 := by
                  simp only [map_mul, rM]; ring
          have hadd_mem : ∀ {y1 y2 : WittK k p},
              (∃ f : Monom k p B n →₀ WittVector p k, y1 = f.sum (fun e z => Fpow k p n z * tMonom k p B e.1)) →
              (∃ f : Monom k p B n →₀ WittVector p k, y2 = f.sum (fun e z => Fpow k p n z * tMonom k p B e.1)) →
              ∃ f : Monom k p B n →₀ WittVector p k, y1 + y2 = f.sum (fun e z => Fpow k p n z * tMonom k p B e.1) := by
            rintro _ _ ⟨f1, rfl⟩ ⟨f2, rfl⟩
            exact ⟨f1 + f2, (Finsupp.sum_add_index' (fun _ => by simp)
              (fun _ _ _ => by rw [map_add, add_mul])).symm⟩
          have hfin_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → WittK k p),
              (∀ i ∈ s, ∃ f : Monom k p B n →₀ WittVector p k,
                g i = f.sum (fun e z => Fpow k p n z * tMonom k p B e.1)) →
              ∃ f : Monom k p B n →₀ WittVector p k,
                ∑ i ∈ s, g i = f.sum (fun e z => Fpow k p n z * tMonom k p B e.1) := by
            intro ι s g
            refine Finset.induction_on s (fun _ => ⟨0, by simp⟩) ?_
            intro a s' ha ih hg
            rw [Finset.sum_insert ha]
            exact hadd_mem (hg a (Finset.mem_insert_self a s'))
              (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
          rintro _ _ ⟨f1, rfl⟩ ⟨f2, rfl⟩
          rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
          refine hfin_sum f1.support _ fun e1 _ => ?_
          rw [Finset.mul_sum]
          exact hfin_sum f2.support _ fun e2 _ => hterm _ _ e1 e2 }
    have hle : SSub k p B n ≤ T := by
      rw [SSub, Subring.closure_le]
      rintro y (⟨b, rfl⟩ | ⟨z, rfl⟩)
      · cases n with
        | zero =>
          let e0 : Monom k p B 0 := ⟨0, fun _ => by simp⟩
          refine ⟨Finsupp.single e0 (WittVector.teichmuller p b.1), ?_⟩
          rw [Finsupp.sum_single_index (by simp), tMonom_zero, mul_one]
          simp [Fpow, frobRingHom, teichB]
        | succ m =>
          let eb : Monom k p B (m + 1) := ⟨Finsupp.single b 1, fun b' => by
            by_cases h : b' = b
            · subst h
              rw [Finsupp.single_eq_same]
              exact one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero m)
            · rw [Finsupp.single_eq_of_ne h]
              exact pow_pos hp.out.pos _⟩
          refine ⟨Finsupp.single eb 1, ?_⟩
          rw [Finsupp.sum_single_index (by simp), map_one, one_mul]
          simp [eb, tMonom, Finsupp.prod_single_index]
      · let e0 : Monom k p B n := ⟨0, fun _ => pow_pos hp.out.pos n⟩
        refine ⟨Finsupp.single e0 z, ?_⟩
        rw [Finsupp.sum_single_index (by simp), tMonom_zero, mul_one]
    exact hle hx
  · rintro ⟨f, rfl⟩
    rw [Finsupp.sum]
    refine Subring.sum_mem _ fun e _ => Subring.mul_mem _ ?_ ?_
    · exact Subring.subset_closure (Or.inr ⟨f e, rfl⟩)
    · simp only [tMonom, Finsupp.prod]
      exact (SSub k p B n).prod_mem fun b _ => (SSub k p B n).pow_mem
        (Subring.subset_closure (Or.inl ⟨b, rfl⟩)) _

lemma SSub_inter_p (hBindep : pIndep k p B)
    (hBspan : ∀ x : k, ∃ f : Monom k p B 1 →₀ k,
      f.sum (fun e c => c ^ p * monomVal k p e) = x)
    (n : ℕ) {x : WittK k p} (hx : x ∈ SSub k p B (n + 1))
    (hxp : x ∈ Ideal.span {(p : WittK k p)}) :
    ∃ y ∈ SSub k p B n, x = (p : WittK k p) * y := by
  classical
  obtain ⟨f, rfl⟩ := (mem_SSub_iff_exists_sum k p B (n + 1) x).mp hx
  have hx0 : (f.sum (fun e z => Fpow k p (n + 1) z * tMonom k p B e.1)).coeff 0 = 0 :=
    (WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mp hxp
  let f0 : Monom k p B (n + 1) →₀ k := f.mapRange (fun z => z.coeff 0) (WittVector.zero_coeff p k 0)
  have hf0_sum : f0.sum (fun e c => c ^ (p ^ (n + 1)) * monomVal k p e) = 0 := by
    apply iotaK_injective k p
    rw [map_zero, ← hx0]
    change iotaK k p (f0.sum (fun e c => c ^ (p ^ (n + 1)) * monomVal k p e)) =
      WittVector.constantCoeff (f.sum (fun e z => Fpow k p (n + 1) z * tMonom k p B e.1))
    rw [Finsupp.sum_mapRange_index (fun _ => by simp [zero_pow (pow_ne_zero (n + 1) hp.out.ne_zero)])]
    rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_mul, map_mul]
    congr 1
    · exact (Fpow_coeff k p (n + 1) (f e) 0).symm
    · exact (tMonom_coeff_zero k p B e.1).symm
  have hf0_zero : f0 = 0 :=
    (pBasis_pow_repr k p hBindep hBspan (n + 1)).1 f0 hf0_sum
  have hcoeff0 : ∀ e : Monom k p B (n + 1), (f e).coeff 0 = 0 := fun e => by
    have := congrArg (fun g : Monom k p B (n + 1) →₀ k => g e) hf0_zero
    simpa [f0] using this
  have hshift : ∀ e : Monom k p B (n + 1), f e = WittVector.verschiebung ((f e).shift 1) := fun e => by
    have h1 := WittVector.eq_iterate_verschiebung (x := f e) (n := 1) (fun i hi => by
      have : i = 0 := by omega
      subst this
      exact hcoeff0 e)
    simpa using h1
  let y : WittK k p := f.sum (fun e z => Fpow k p n (z.shift 1) * tMonom k p B e.1)
  have hy_mem : y ∈ SSub k p B n := by
    dsimp only [y]
    rw [Finsupp.sum]
    refine Subring.sum_mem _ fun e _ => Subring.mul_mem _ ?_ ?_
    · exact Subring.subset_closure (Or.inr ⟨(f e).shift 1, rfl⟩)
    · simp only [tMonom, Finsupp.prod]
      exact (SSub k p B n).prod_mem fun b _ => (SSub k p B n).pow_mem
        (Subring.subset_closure (Or.inl ⟨b, rfl⟩)) _
  refine ⟨y, hy_mem, ?_⟩
  dsimp only [y]
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  conv_lhs => rw [hshift e, Fpow_succ_verschiebung]
  ring

lemma coeff_zero_mem_range_of_mem_SSub (n : ℕ) {x : WittK k p} (hx : x ∈ SSub k p B n) :
    ∃ a : k, x.coeff 0 = iotaK k p a := by
  obtain ⟨f, rfl⟩ := (mem_SSub_iff_exists_sum k p B n x).mp hx
  refine ⟨f.sum (fun e z => (z.coeff 0) ^ (p ^ n) * monomVal k p e), ?_⟩
  change WittVector.constantCoeff (f.sum (fun e z => Fpow k p n z * tMonom k p B e.1)) = _
  rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, map_mul]
  congr 1
  · exact Fpow_coeff k p n (f e) 0
  · exact tMonom_coeff_zero k p B e.1

lemma exists_mem_SSub_coeff_zero_eq (hBindep : pIndep k p B)
    (hBspan : ∀ x : k, ∃ f : Monom k p B 1 →₀ k,
      f.sum (fun e c => c ^ p * monomVal k p e) = x)
    (n : ℕ) (a : k) :
    ∃ x ∈ SSub k p B n, x.coeff 0 = iotaK k p a := by
  classical
  obtain ⟨f, hf⟩ := (pBasis_pow_repr k p hBindep hBspan n).2 a
  let fW : Monom k p B n →₀ WittVector p k :=
    f.mapRange (fun c => WittVector.teichmuller p c) (WittVector.teichmuller_zero p)
  let x : WittK k p := fW.sum (fun e z => Fpow k p n z * tMonom k p B e.1)
  refine ⟨x, (mem_SSub_iff_exists_sum k p B n x).mpr ⟨fW, rfl⟩, ?_⟩
  change WittVector.constantCoeff x = iotaK k p a
  rw [← hf]
  dsimp only [x, fW]
  rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
  rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, map_mul]
  congr 1
  · exact Fpow_coeff k p n (WittVector.teichmuller p (f e)) 0
  · exact tMonom_coeff_zero k p B e.1

lemma SSub_le_SSub_add_pow (hBindep : pIndep k p B)
    (hBspan : ∀ x : k, ∃ f : Monom k p B 1 →₀ k,
      f.sum (fun e c => c ^ p * monomVal k p e) = x) :
    ∀ n m : ℕ, 1 ≤ n → n ≤ m → ∀ x ∈ SSub k p B n,
      ∃ y ∈ SSub k p B m, x - y ∈ Ideal.span {(p : WittK k p) ^ n} := by
  intro n
  induction n with
  | zero => intro m h0; omega
  | succ n ih =>
    intro m _ hnm x hx
    cases n with
    | zero =>
      obtain ⟨a, ha⟩ := coeff_zero_mem_range_of_mem_SSub k p B 1 hx
      obtain ⟨y, hy, hy0⟩ := exists_mem_SSub_coeff_zero_eq k p B hBindep hBspan m a
      refine ⟨y, hy, ?_⟩
      rw [pow_one, WittVector.mem_span_p_iff_coeff_zero_eq_zero]
      rw [← WittVector.constantCoeff_apply, map_sub]
      change x.coeff 0 - y.coeff 0 = 0
      rw [ha, hy0, sub_self]
    | succ n' =>
      obtain ⟨a, ha⟩ := coeff_zero_mem_range_of_mem_SSub k p B (n' + 2) hx
      obtain ⟨y0, hy0_mem, hy0_coeff⟩ := exists_mem_SSub_coeff_zero_eq k p B hBindep hBspan m a
      have hy0_le : y0 ∈ SSub k p B (n' + 2) := SSub_antitone k p B hnm hy0_mem
      have hdiff_p : x - y0 ∈ Ideal.span {(p : WittK k p)} := by
        rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero, ← WittVector.constantCoeff_apply, map_sub]
        change x.coeff 0 - y0.coeff 0 = 0
        rw [ha, hy0_coeff, sub_self]
      obtain ⟨u, hu_mem, hxu⟩ := SSub_inter_p k p B hBindep hBspan (n' + 1)
        ((SSub k p B (n' + 2)).sub_mem hx hy0_le) hdiff_p
      obtain ⟨v, hv_mem, huv⟩ := ih m (Nat.succ_le_succ (Nat.zero_le _)) (by omega) u hu_mem
      refine ⟨y0 + (p : WittK k p) * v, (SSub k p B m).add_mem hy0_mem
        ((SSub k p B m).mul_mem (natCast_mem _ p) hv_mem), ?_⟩
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp huv
      rw [Ideal.mem_span_singleton]
      refine ⟨w, ?_⟩
      have h1 : x - (y0 + (p : WittK k p) * v) = (p : WittK k p) * (u - v) := by
        linear_combination hxu
      rw [h1, hw]
      ring

noncomputable def BSub (n : ℕ) : Subring (WittK k p) where
  carrier := { x : WittK k p | ∃ s ∈ SSub k p B n, x - s ∈ Ideal.span {(p : WittK k p) ^ n} }
  zero_mem' := ⟨0, (SSub k p B n).zero_mem, by simp⟩
  one_mem' := ⟨1, (SSub k p B n).one_mem, by simp⟩
  add_mem' := by
    rintro x y ⟨sx, hsx, hx⟩ ⟨sy, hsy, hy⟩
    refine ⟨sx + sy, (SSub k p B n).add_mem hsx hsy, ?_⟩
    have : x + y - (sx + sy) = (x - sx) + (y - sy) := by ring
    rw [this]
    exact Ideal.add_mem _ hx hy
  neg_mem' := by
    rintro x ⟨sx, hsx, hx⟩
    refine ⟨-sx, (SSub k p B n).neg_mem hsx, ?_⟩
    have : -x - -sx = -(x - sx) := by ring
    rw [this]
    exact Submodule.neg_mem _ hx
  mul_mem' := by
    rintro x y ⟨sx, hsx, hx⟩ ⟨sy, hsy, hy⟩
    refine ⟨sx * sy, (SSub k p B n).mul_mem hsx hsy, ?_⟩
    have : x * y - sx * sy = (x - sx) * y + sx * (y - sy) := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_right y _ hx) (Ideal.mul_mem_left _ sx hy)

lemma BSub_antitone : Antitone (BSub k p B) := by
  refine antitone_nat_of_succ_le fun n x ⟨s, hs, hxs⟩ => ?_
  refine ⟨s, SSub_antitone k p B (Nat.le_succ n) hs, ?_⟩
  have hle : Ideal.span {(p : WittK k p) ^ (n + 1)} ≤ Ideal.span {(p : WittK k p) ^ n} := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact pow_dvd_pow _ (Nat.le_succ n)
  exact hle hxs

noncomputable def CohenSub : Subring (WittK k p) :=
  ⨅ n : ℕ, BSub k p B (n + 1)

abbrev CohenRing : Type := CohenSub k p B

lemma mem_CohenSub_iff (x : WittK k p) :
    x ∈ CohenSub k p B ↔ ∀ n : ℕ, 1 ≤ n → x ∈ BSub k p B n := by
  simp only [CohenSub, Subring.mem_iInf]
  constructor
  · intro h n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact h m
  · intro h n
    exact h (n + 1) (Nat.succ_le_succ (Nat.zero_le n))

lemma exists_cohen_sub_mem_pow (hBindep : pIndep k p B)
    (hBspan : ∀ x : k, ∃ f : Monom k p B 1 →₀ k,
      f.sum (fun e c => c ^ p * monomVal k p e) = x)
    (n : ℕ) (hn : 1 ≤ n) {s : WittK k p} (hs : s ∈ SSub k p B n) :
    ∃ c : CohenRing k p B, (c : WittK k p) - s ∈ Ideal.span {(p : WittK k p) ^ n} := by
  classical
  have hstep : ∀ k0 : ℕ, ∀ x ∈ SSub k p B (n + k0),
      ∃ y ∈ SSub k p B (n + k0 + 1), x - y ∈ Ideal.span {(p : WittK k p) ^ (n + k0)} :=
    fun k0 x hx => SSub_le_SSub_add_pow k p B hBindep hBspan (n + k0) (n + k0 + 1)
      (by omega) (Nat.le_succ _) x hx
  let seq : (j : ℕ) → { x : WittK k p // x ∈ SSub k p B (n + j) } :=
    Nat.rec ⟨s, hs⟩ fun j prev =>
      ⟨(hstep j prev.1 prev.2).choose, (hstep j prev.1 prev.2).choose_spec.1⟩
  have hseq_diff : ∀ j : ℕ, (seq j).1 - (seq (j + 1)).1 ∈ Ideal.span {(p : WittK k p) ^ (n + j)} :=
    fun j => (hstep j (seq j).1 (seq j).2).choose_spec.2
  have hseq_le : ∀ {i j : ℕ}, i ≤ j →
      (seq i).1 - (seq j).1 ∈ Ideal.span {(p : WittK k p) ^ (n + i)} := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have h1 : (seq i).1 - (seq (j + 1)).1 = ((seq i).1 - (seq j).1) + ((seq j).1 - (seq (j + 1)).1) := by
        ring
      rw [h1]
      refine Ideal.add_mem _ ih ?_
      have hle : Ideal.span {(p : WittK k p) ^ (n + j)} ≤ Ideal.span {(p : WittK k p) ^ (n + i)} := by
        rw [Ideal.span_singleton_le_span_singleton]
        exact pow_dvd_pow _ (Nat.add_le_add_left hij n)
      exact hle (hseq_diff j)
  let cauchy : ℕ → WittK k p := fun m => (seq m).1
  have hcauchy : ∀ {a b : ℕ}, a ≤ b →
      cauchy a ≡ cauchy b [SMOD (Ideal.span {(p : WittK k p)} ^ a • (⊤ : Submodule (WittK k p) (WittK k p)))] := by
    intro a b hab
    rw [SModEq.sub_mem, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top]
    have hle : Ideal.span {(p : WittK k p) ^ (n + a)} ≤ Ideal.span {(p : WittK k p) ^ a} := by
      rw [Ideal.span_singleton_le_span_singleton]
      exact pow_dvd_pow _ (Nat.le_add_left a n)
    exact hle (hseq_le hab)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {(p : WittK k p)}) (M := WittK k p) cauchy hcauchy
  have hL_diff : ∀ j : ℕ, L - (seq j).1 ∈ Ideal.span {(p : WittK k p) ^ (n + j)} := by
    intro j
    have h1 := hL (n + j)
    rw [SModEq.sub_mem, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top] at h1
    have h1' : L - (seq (n + j)).1 ∈ Ideal.span {(p : WittK k p) ^ (n + j)} := by
      simpa [cauchy, neg_sub] using Submodule.neg_mem _ h1
    have h2 : (seq (n + j)).1 - (seq j).1 ∈ Ideal.span {(p : WittK k p) ^ (n + j)} := by
      have hneg := Submodule.neg_mem _ (hseq_le (Nat.le_add_left j n))
      simpa [neg_sub] using hneg
    have h3 : L - (seq j).1 = (L - (seq (n + j)).1) + ((seq (n + j)).1 - (seq j).1) := by ring
    rw [h3]
    exact Ideal.add_mem _ h1' h2
  have hL_mem : L ∈ CohenSub k p B := by
    rw [mem_CohenSub_iff]
    intro m hm
    by_cases hmn : m ≤ n
    · refine BSub_antitone k p B hmn ⟨s, hs, ?_⟩
      simpa [seq] using hL_diff 0
    · obtain ⟨j, rfl⟩ : ∃ j, m = n + j := ⟨m - n, by omega⟩
      exact ⟨(seq j).1, (seq j).2, hL_diff j⟩
  refine ⟨⟨L, hL_mem⟩, ?_⟩
  simpa [seq] using hL_diff 0

lemma CohenRing_inter_p (hBindep : pIndep k p B)
    (hBspan : ∀ x : k, ∃ f : Monom k p B 1 →₀ k,
      f.sum (fun e c => c ^ p * monomVal k p e) = x)
    (c : CohenRing k p B) (hcp : (c : WittK k p) ∈ Ideal.span {(p : WittK k p)}) :
    ∃ c' : CohenRing k p B, c = (p : CohenRing k p B) * c' := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hcp
  have hy_mem : y ∈ CohenSub k p B := by
    rw [mem_CohenSub_iff]
    intro n hn
    have hc_mem : (c : WittK k p) ∈ BSub k p B (n + 1) :=
      (mem_CohenSub_iff k p B _).mp c.2 (n + 1) (by omega)
    obtain ⟨s, hs, hcs⟩ := hc_mem
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hcs
    have hsp : s ∈ Ideal.span {(p : WittK k p)} := by
      rw [Ideal.mem_span_singleton]
      refine ⟨y - (p : WittK k p) ^ n * w, ?_⟩
      calc s = (c : WittK k p) - ((c : WittK k p) - s) := by ring
        _ = (p : WittK k p) * y - (p : WittK k p) ^ (n + 1) * w := by rw [hw, hy]
        _ = (p : WittK k p) * (y - (p : WittK k p) ^ n * w) := by rw [pow_succ']; ring
    obtain ⟨t, ht, hst⟩ := SSub_inter_p k p B hBindep hBspan n hs hsp
    refine ⟨t, ht, ?_⟩
    rw [Ideal.mem_span_singleton]
    refine ⟨w, ?_⟩
    have hmul : (p : WittK k p) * (y - t) = (p : WittK k p) * ((p : WittK k p) ^ n * w) := by
      calc (p : WittK k p) * (y - t)
          = (c : WittK k p) - s := by rw [hy, hst]; ring
        _ = (p : WittK k p) ^ (n + 1) * w := hw
        _ = (p : WittK k p) * ((p : WittK k p) ^ n * w) := by rw [pow_succ']; ring
    have hmul0 : (y - t - (p : WittK k p) ^ n * w) * (p : WittK k p) = 0 := by
      linear_combination hmul
    exact sub_eq_zero.mp (WittVector.eq_zero_of_p_mul_eq_zero _ hmul0)
  refine ⟨⟨y, hy_mem⟩, Subtype.ext ?_⟩
  simpa using hy

lemma CohenRing_inter_p_pow (hBindep : pIndep k p B)
    (hBspan : ∀ x : k, ∃ f : Monom k p B 1 →₀ k,
      f.sum (fun e c => c ^ p * monomVal k p e) = x)
    (n : ℕ) (c : CohenRing k p B) :
    (c : WittK k p) ∈ Ideal.span {(p : WittK k p) ^ n} ↔
      c ∈ Ideal.span {(p : CohenRing k p B) ^ n} := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    constructor
    · intro hc
      have hcp : (c : WittK k p) ∈ Ideal.span {(p : WittK k p)} := by
        have hle : Ideal.span {(p : WittK k p) ^ (n + 1)} ≤ Ideal.span {(p : WittK k p)} := by
          rw [Ideal.span_singleton_le_span_singleton]
          exact dvd_pow_self _ (Nat.succ_ne_zero n)
        exact hle hc
      obtain ⟨c', rfl⟩ := CohenRing_inter_p k p B hBindep hBspan c hcp
      have hc' : (c' : WittK k p) ∈ Ideal.span {(p : WittK k p) ^ n} := by
        obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hc
        rw [Ideal.mem_span_singleton]
        refine ⟨w, ?_⟩
        have hmul0 : ((c' : WittK k p) - (p : WittK k p) ^ n * w) * (p : WittK k p) = 0 := by
          have : (p : WittK k p) * (c' : WittK k p) = (p : WittK k p) ^ (n + 1) * w := by
            simpa using hw
          rw [pow_succ'] at this
          linear_combination this
        exact sub_eq_zero.mp (WittVector.eq_zero_of_p_mul_eq_zero _ hmul0)
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp ((ih c').mp hc')
      rw [Ideal.mem_span_singleton]
      refine ⟨d, ?_⟩
      rw [hd, pow_succ']
      ring
    · intro hc
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hc
      rw [Ideal.mem_span_singleton]
      exact ⟨(d : WittK k p), by simpa using congrArg Subtype.val hd⟩

lemma CohenRing_isUnit_of_coeff_zero_ne_zero (hBindep : pIndep k p B)
    (hBspan : ∀ x : k, ∃ f : Monom k p B 1 →₀ k,
      f.sum (fun e c => c ^ p * monomVal k p e) = x)
    (c : CohenRing k p B) (hc : (c : WittK k p).coeff 0 ≠ 0) : IsUnit c := by
  have huW : IsUnit (c : WittK k p) := WittVector.isUnit_of_coeff_zero_ne_zero _ hc
  let uW : (WittK k p)ˣ := huW.unit
  let uWinv : WittK k p := (uW⁻¹ : (WittK k p)ˣ)
  have huWinv_mul : uWinv * (c : WittK k p) = 1 := uW.inv_mul
  have hmul_uWinv : (c : WittK k p) * uWinv = 1 := uW.mul_inv
  have hinv_mem : uWinv ∈ CohenSub k p B := by
    rw [mem_CohenSub_iff]
    intro n hn
    have hc1 : (c : WittK k p) ∈ BSub k p B 1 := (mem_CohenSub_iff k p B _).mp c.2 1 le_rfl
    obtain ⟨s1, hs1, hcs1⟩ := hc1
    obtain ⟨a0, ha0⟩ := coeff_zero_mem_range_of_mem_SSub k p B 1 hs1
    have hca0 : (c : WittK k p).coeff 0 = iotaK k p a0 := by
      have h0 := (WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mp (by simpa using hcs1)
      rw [← WittVector.constantCoeff_apply, map_sub, sub_eq_zero] at h0
      exact h0.trans ha0
    have ha0_ne : a0 ≠ 0 := fun h0 => hc (by rw [hca0, h0, map_zero])
    obtain ⟨b0, hb0_mem, hb0_coeff⟩ := exists_mem_SSub_coeff_zero_eq k p B hBindep hBspan n a0⁻¹
    have h1_sub : 1 - (c : WittK k p) * b0 ∈ Ideal.span {(p : WittK k p)} := by
      rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero, ← WittVector.constantCoeff_apply,
        map_sub, map_one, map_mul]
      change 1 - (c : WittK k p).coeff 0 * b0.coeff 0 = 0
      rw [hca0, hb0_coeff, ← map_mul, mul_inv_cancel₀ ha0_ne, map_one, sub_self]
    let d : WittK k p := 1 - (c : WittK k p) * b0
    have hd_mem : d ∈ BSub k p B n :=
      (BSub k p B n).sub_mem (BSub k p B n).one_mem
        ((BSub k p B n).mul_mem ((mem_CohenSub_iff k p B _).mp c.2 n hn) ⟨b0, hb0_mem, by simp⟩)
    let invApprox : WittK k p := b0 * ∑ i ∈ Finset.range n, d ^ i
    have hinvApprox_mem : invApprox ∈ BSub k p B n :=
      (BSub k p B n).mul_mem ⟨b0, hb0_mem, by simp⟩
        ((BSub k p B n).sum_mem fun i _ => (BSub k p B n).pow_mem hd_mem i)
    have hmul_eq : (c : WittK k p) * invApprox = 1 - d ^ n := by
      have hgeom : (1 - d) * ∑ i ∈ Finset.range n, d ^ i = 1 - d ^ n := by
        have := geom_sum_mul d n
        linear_combination -this
      have h1d : (c : WittK k p) * b0 = 1 - d := by dsimp only [d]; ring
      calc (c : WittK k p) * invApprox
          = ((c : WittK k p) * b0) * ∑ i ∈ Finset.range n, d ^ i := by dsimp only [invApprox]; ring
        _ = (1 - d) * ∑ i ∈ Finset.range n, d ^ i := by rw [h1d]
        _ = 1 - d ^ n := hgeom
    have hdn : d ^ n ∈ Ideal.span {(p : WittK k p) ^ n} := by
      rw [← Ideal.span_singleton_pow]
      exact Ideal.pow_mem_pow h1_sub n
    have hdiff : uWinv - invApprox ∈ Ideal.span {(p : WittK k p) ^ n} := by
      have hcalc : uWinv - invApprox = uWinv * d ^ n := by
        calc uWinv - invApprox
            = uWinv - uWinv * ((c : WittK k p) * invApprox) := by
              rw [← mul_assoc, huWinv_mul, one_mul]
          _ = uWinv * (1 - (c : WittK k p) * invApprox) := by ring
          _ = uWinv * d ^ n := by rw [hmul_eq]; ring
      rw [hcalc]
      exact Ideal.mul_mem_left _ _ hdn
    obtain ⟨s, hs, hinv_s⟩ := hinvApprox_mem
    refine ⟨s, hs, ?_⟩
    have : uWinv - s = (uWinv - invApprox) + (invApprox - s) := by ring
    rw [this]
    exact Ideal.add_mem _ hdiff hinv_s
  refine ⟨⟨c, ⟨uWinv, hinv_mem⟩, ?_, ?_⟩, rfl⟩
  · exact Subtype.ext hmul_uWinv
  · exact Subtype.ext huWinv_mul

lemma CohenRing_isDVR (hBindep : pIndep k p B)
    (hBspan : ∀ x : k, ∃ f : Monom k p B 1 →₀ k,
      f.sum (fun e c => c ^ p * monomVal k p e) = x) :
    IsDiscreteValuationRing (CohenRing k p B) := by
  have hp_not_unit : ¬ IsUnit (p : CohenRing k p B) := by
    intro hu
    have huW : IsUnit (p : WittK k p) := by
      have := hu.map (CohenSub k p B).subtype
      simpa using this
    exact (WittVector.irreducible p (k := PerfK k p)).not_isUnit huW
  have hp_irred : Irreducible (p : CohenRing k p B) := by
    refine ⟨hp_not_unit, fun a b hab => ?_⟩
    have habW : (p : WittK k p) = (a : WittK k p) * (b : WittK k p) := by
      simpa using congrArg Subtype.val hab
    rcases (WittVector.irreducible p (k := PerfK k p)).isUnit_or_isUnit habW with ha | hb
    · left
      have ha0 : (a : WittK k p).coeff 0 ≠ 0 := by
        intro h0
        have hp_mem : (a : WittK k p) ∈ Ideal.span {(p : WittK k p)} :=
          (WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mpr h0
        obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hp_mem
        exact (WittVector.irreducible p (k := PerfK k p)).not_isUnit (isUnit_of_mul_isUnit_left (hw ▸ ha))
      exact CohenRing_isUnit_of_coeff_zero_ne_zero k p B hBindep hBspan a ha0
    · right
      have hb0 : (b : WittK k p).coeff 0 ≠ 0 := by
        intro h0
        have hp_mem : (b : WittK k p) ∈ Ideal.span {(p : WittK k p)} :=
          (WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mpr h0
        obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hp_mem
        exact (WittVector.irreducible p (k := PerfK k p)).not_isUnit (isUnit_of_mul_isUnit_left (hw ▸ hb))
      exact CohenRing_isUnit_of_coeff_zero_ne_zero k p B hBindep hBspan b hb0
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨p, hp_irred, fun {x} hx => ?_⟩
  have hxW : (x : WittK k p) ≠ 0 := fun h0 => hx (Subtype.ext h0)
  obtain ⟨m, uW, hxu⟩ := WittVector.exists_eq_pow_p_mul' (x : WittK k p) hxW
  have hx_pow : x ∈ Ideal.span {(p : CohenRing k p B) ^ m} := by
    rw [← CohenRing_inter_p_pow k p B hBindep hBspan m x, Ideal.mem_span_singleton]
    exact ⟨(uW : WittK k p), hxu⟩
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hx_pow
  have huW_eq : (u : WittK k p) = (uW : WittK k p) := by
    have hmul : (p : WittK k p) ^ m * (u : WittK k p) = (p : WittK k p) ^ m * (uW : WittK k p) := by
      have := congrArg Subtype.val hu
      simpa [hxu] using this.symm
    exact mul_left_cancel₀ (pow_ne_zero m (WittVector.p_nonzero p (PerfK k p))) hmul
  have hu0 : (u : WittK k p).coeff 0 ≠ 0 := by
    rw [huW_eq]
    intro h0
    have hp_mem : (uW : WittK k p) ∈ Ideal.span {(p : WittK k p)} :=
      (WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mpr h0
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hp_mem
    exact (WittVector.irreducible p (k := PerfK k p)).not_isUnit (isUnit_of_mul_isUnit_left (hw ▸ uW.isUnit))
  have hu_unit : IsUnit u := CohenRing_isUnit_of_coeff_zero_ne_zero k p B hBindep hBspan u hu0
  refine ⟨m, hu_unit.unit, ?_⟩
  rw [hu_unit.unit_spec]
  exact hu.symm

lemma CohenRing_maximalIdeal_eq_span_p (hBindep : pIndep k p B)
    (hBspan : ∀ x : k, ∃ f : Monom k p B 1 →₀ k,
      f.sum (fun e c => c ^ p * monomVal k p e) = x)
    [IsDiscreteValuationRing (CohenRing k p B)] :
    maximalIdeal (CohenRing k p B) = Ideal.span {(p : CohenRing k p B)} := by
  refine le_antisymm ?_ ?_
  · intro c hc
    have hc0 : (c : WittK k p).coeff 0 = 0 := by
      by_contra hne
      exact hc (CohenRing_isUnit_of_coeff_zero_ne_zero k p B hBindep hBspan c hne)
    have hcp : (c : WittK k p) ∈ Ideal.span {(p : WittK k p)} :=
      (WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mpr hc0
    obtain ⟨c', rfl⟩ := CohenRing_inter_p k p B hBindep hBspan c hcp
    exact Ideal.mem_span_singleton.mpr ⟨c', rfl⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    intro hu
    exact (WittVector.irreducible p (k := PerfK k p)).not_isUnit
      (by simpa using hu.map (CohenSub k p B).subtype)

lemma CohenRing_isAdicComplete (hBindep : pIndep k p B)
    (hBspan : ∀ x : k, ∃ f : Monom k p B 1 →₀ k,
      f.sum (fun e c => c ^ p * monomVal k p e) = x)
    [IsDiscreteValuationRing (CohenRing k p B)] :
    IsAdicComplete (maximalIdeal (CohenRing k p B)) (CohenRing k p B) := by
  rw [CohenRing_maximalIdeal_eq_span_p k p B hBindep hBspan]
  refine { haus' := ?_, prec' := ?_ }
  · intro c hc
    apply Subtype.ext
    refine IsHausdorff.haus' (I := Ideal.span {(p : WittK k p)}) (M := WittK k p) (c : WittK k p) fun n => ?_
    have hcn := hc n
    rw [SModEq.zero, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top] at hcn ⊢
    exact (CohenRing_inter_p_pow k p B hBindep hBspan n c).mpr hcn
  · intro f hf
    have hfW : ∀ {m n : ℕ}, m ≤ n →
        (f m : WittK k p) ≡ (f n : WittK k p)
          [SMOD (Ideal.span {(p : WittK k p)} ^ m • (⊤ : Submodule (WittK k p) (WittK k p)))] := by
      intro m n hmn
      have h := hf hmn
      rw [SModEq.sub_mem, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top] at h ⊢
      exact (CohenRing_inter_p_pow k p B hBindep hBspan m (f m - f n)).mpr h
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {(p : WittK k p)}) (M := WittK k p)
      (fun m => (f m : WittK k p)) hfW
    have hL_mem : L ∈ CohenSub k p B := by
      rw [mem_CohenSub_iff]
      intro n hn
      have hLn := hL n
      rw [SModEq.sub_mem, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top] at hLn
      have hLn' : L - (f n : WittK k p) ∈ Ideal.span {(p : WittK k p) ^ n} := by
        simpa [neg_sub] using Submodule.neg_mem _ hLn
      obtain ⟨s, hs, hfs⟩ := (mem_CohenSub_iff k p B _).mp (f n).2 n hn
      refine ⟨s, hs, ?_⟩
      have : L - s = (L - (f n : WittK k p)) + ((f n : WittK k p) - s) := by ring
      rw [this]
      exact Ideal.add_mem _ hLn' hfs
    refine ⟨⟨L, hL_mem⟩, fun n => ?_⟩
    rw [SModEq.sub_mem, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top]
    rw [← CohenRing_inter_p_pow k p B hBindep hBspan n]
    have hLn := hL n
    rw [SModEq.sub_mem, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top] at hLn
    simpa using hLn

lemma cohen_exists_coeff_zero (c : CohenRing k p B) :
    ∃ a : k, (c : WittK k p).coeff 0 = iotaK k p a := by
  obtain ⟨s, hs, hcs⟩ := (mem_CohenSub_iff k p B _).mp c.2 1 le_rfl
  obtain ⟨a, ha⟩ := coeff_zero_mem_range_of_mem_SSub k p B 1 hs
  refine ⟨a, ?_⟩
  have hdiff := (WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mp (by simpa using hcs)
  rw [← WittVector.constantCoeff_apply, map_sub, sub_eq_zero] at hdiff
  simp only [WittVector.constantCoeff_apply] at hdiff
  exact hdiff.trans ha

noncomputable def cohenToK : CohenRing k p B →+* k :=
  { toFun := fun c => (cohen_exists_coeff_zero k p B c).choose
    map_one' := by
      apply iotaK_injective k p
      rw [← (cohen_exists_coeff_zero k p B 1).choose_spec, map_one]
      exact WittVector.one_coeff_zero (p := p) (R := PerfK k p)
    map_mul' := fun x y => by
      apply iotaK_injective k p
      rw [map_mul, ← (cohen_exists_coeff_zero k p B _).choose_spec,
        ← (cohen_exists_coeff_zero k p B x).choose_spec,
        ← (cohen_exists_coeff_zero k p B y).choose_spec]
      exact WittVector.mul_coeff_zero _ _
    map_zero' := by
      apply iotaK_injective k p
      rw [← (cohen_exists_coeff_zero k p B 0).choose_spec, map_zero]
      exact WittVector.zero_coeff p (PerfK k p) 0
    map_add' := fun x y => by
      apply iotaK_injective k p
      rw [map_add, ← (cohen_exists_coeff_zero k p B _).choose_spec,
        ← (cohen_exists_coeff_zero k p B x).choose_spec,
        ← (cohen_exists_coeff_zero k p B y).choose_spec]
      exact WittVector.add_coeff_zero _ _ }

lemma iotaK_cohenToK (c : CohenRing k p B) :
    iotaK k p (cohenToK k p B c) = (c : WittK k p).coeff 0 :=
  (cohen_exists_coeff_zero k p B c).choose_spec.symm

lemma cohenToK_surjective (hBindep : pIndep k p B)
    (hBspan : ∀ x : k, ∃ f : Monom k p B 1 →₀ k,
      f.sum (fun e c => c ^ p * monomVal k p e) = x) :
    Function.Surjective (cohenToK k p B) := by
  intro a
  obtain ⟨s, hs, hs0⟩ := exists_mem_SSub_coeff_zero_eq k p B hBindep hBspan 1 a
  obtain ⟨c, hc⟩ := exists_cohen_sub_mem_pow k p B hBindep hBspan 1 le_rfl hs
  refine ⟨c, iotaK_injective k p ?_⟩
  rw [iotaK_cohenToK, ← hs0]
  have hdiff := (WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mp (by simpa using hc)
  rw [← WittVector.constantCoeff_apply, map_sub, sub_eq_zero] at hdiff
  exact hdiff

lemma ker_cohenToK (hBindep : pIndep k p B)
    (hBspan : ∀ x : k, ∃ f : Monom k p B 1 →₀ k,
      f.sum (fun e c => c ^ p * monomVal k p e) = x)
    [IsDiscreteValuationRing (CohenRing k p B)] :
    RingHom.ker (cohenToK k p B) = maximalIdeal (CohenRing k p B) := by
  rw [CohenRing_maximalIdeal_eq_span_p k p B hBindep hBspan]
  ext c
  rw [RingHom.mem_ker, ← (iotaK_injective k p).eq_iff, map_zero, iotaK_cohenToK,
    ← WittVector.mem_span_p_iff_coeff_zero_eq_zero]
  simpa using CohenRing_inter_p_pow k p B hBindep hBspan 1 c

lemma CohenRing_residueField_charP (hBindep : pIndep k p B)
    (hBspan : ∀ x : k, ∃ f : Monom k p B 1 →₀ k,
      f.sum (fun e c => c ^ p * monomVal k p e) = x)
    [IsDiscreteValuationRing (CohenRing k p B)] :
    CharP (ResidueField (CohenRing k p B)) p := by
  let e : ResidueField (CohenRing k p B) ≃+* k :=
    (Ideal.quotEquivOfEq (ker_cohenToK k p B hBindep hBspan).symm).trans
      (RingHom.quotientKerEquivOfSurjective (cohenToK_surjective k p B hBindep hBspan))
  exact ⟨fun n => by
    rw [← map_eq_zero_iff e.toRingHom e.injective, map_natCast]
    exact CharP.cast_eq_zero_iff k p n⟩

lemma CohenRing_p_not_mem_maximalIdeal_sq (hBindep : pIndep k p B)
    (hBspan : ∀ x : k, ∃ f : Monom k p B 1 →₀ k,
      f.sum (fun e c => c ^ p * monomVal k p e) = x)
    [IsDiscreteValuationRing (CohenRing k p B)] :
    (p : CohenRing k p B) ∉ maximalIdeal (CohenRing k p B) ^ 2 := by
  rw [CohenRing_maximalIdeal_eq_span_p k p B hBindep hBspan, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  rintro ⟨u, hu⟩
  have hp_ne : (p : CohenRing k p B) ≠ 0 := fun h0 =>
    WittVector.p_nonzero p (PerfK k p) (by simpa using congrArg Subtype.val h0)
  have h1 : (p : CohenRing k p B) * 1 = (p : CohenRing k p B) * ((p : CohenRing k p B) * u) := by
    calc (p : CohenRing k p B) * 1 = (p : CohenRing k p B) := mul_one _
      _ = (p : CohenRing k p B) ^ 2 * u := hu
      _ = (p : CohenRing k p B) * ((p : CohenRing k p B) * u) := by ring
  have hu1 : (p : CohenRing k p B) * u = 1 := (mul_left_cancel₀ hp_ne h1).symm
  have hp_unit : IsUnit (p : CohenRing k p B) := isUnit_iff_exists_inv.mpr ⟨u, hu1⟩
  exact (WittVector.irreducible p (k := PerfK k p)).not_isUnit
    (by simpa using hp_unit.map (CohenSub k p B).subtype)

end CohenRingConstruction

section CohenRingMap

variable (R : Type) [CommRing R] [IsLocalRing R]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField R) p]

lemma map_ghostComponent_eq {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (w : WittVector p A) (n : ℕ) :
    f (WittVector.ghostComponent n w) = WittVector.ghostComponent n (WittVector.map f w) := by
  rw [WittVector.ghostComponent_apply, WittVector.ghostComponent_apply,
    aeval_wittPolynomial, aeval_wittPolynomial, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, map_pow, map_natCast, WittVector.map_coeff]

omit [IsLocalRing R] [CharP (ResidueField R) p] in
lemma pow_p_pow_sub_mem {I : Ideal R} (hpI : (p : R) ∈ I) :
    ∀ (j : ℕ) {x y : R}, x - y ∈ I → x ^ (p ^ j) - y ^ (p ^ j) ∈ I ^ (j + 1) := by
  intro j
  induction j with
  | zero =>
    intro x y hxy
    simpa using hxy
  | succ j ih =>
    intro x y hxy
    let u : R := x ^ (p ^ j)
    let v : R := y ^ (p ^ j)
    have hδ : u - v ∈ I ^ (j + 1) := ih hxy
    let δ : R := u - v
    have hu : u = v + δ := by dsimp only [δ]; ring
    have hexp : x ^ (p ^ (j + 1)) - y ^ (p ^ (j + 1)) = (v + δ) ^ p - v ^ p := by
      rw [pow_succ, pow_mul, pow_mul]
      change u ^ p - v ^ p = (v + δ) ^ p - v ^ p
      rw [hu]
    rw [hexp, add_pow, Finset.sum_range_succ]
    have hlast : v ^ p * δ ^ (p - p) * (p.choose p : R) = v ^ p := by simp
    rw [hlast, add_sub_cancel_right]
    refine Ideal.sum_mem _ fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0
      simp only [pow_zero, one_mul, tsub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hmem1 : δ ^ p ∈ (I ^ (j + 1)) ^ p := Ideal.pow_mem_pow hδ p
      rw [← pow_mul] at hmem1
      have hge : j + 2 ≤ (j + 1) * p := by
        have hp2 : 2 ≤ p := hp.out.two_le
        calc j + 2 ≤ (j + 1) * 2 := by omega
          _ ≤ (j + 1) * p := Nat.mul_le_mul_left (j + 1) hp2
      exact Ideal.pow_le_pow_right hge hmem1
    · have hdvd : p ∣ p.choose i := hp.out.dvd_choose_self hi0 hi
      obtain ⟨c, hc⟩ := hdvd
      have hchoose_mem : (p.choose i : R) ∈ I := by
        rw [hc, Nat.cast_mul]
        exact I.mul_mem_right (c : R) hpI
      have hδ_pow : δ ^ (p - i) ∈ I ^ (j + 1) := by
        have hpos : 1 ≤ p - i := by omega
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
        have hm1 : δ ^ (p - i) = δ ^ m * δ := by rw [hm, pow_succ]
        rw [hm1]
        exact (I ^ (j + 1)).mul_mem_left (δ ^ m) hδ
      have hmul : (p.choose i : R) * δ ^ (p - i) ∈ I ^ (j + 2) := by
        have : I ^ (j + 2) = I * I ^ (j + 1) := by rw [pow_succ']
        rw [this]
        exact Ideal.mul_mem_mul hchoose_mem hδ_pow
      have heq : v ^ i * δ ^ (p - i) * (p.choose i : R) =
          v ^ i * ((p.choose i : R) * δ ^ (p - i)) := by ring
      rw [heq]
      exact (I ^ (j + 2)).mul_mem_left (v ^ i) hmul

noncomputable def secR : ResidueField R → R :=
  fun a => (IsLocalRing.residue_surjective a).choose

lemma residue_secR (a : ResidueField R) : IsLocalRing.residue R (secR R a) = a :=
  (IsLocalRing.residue_surjective a).choose_spec

noncomputable def quotToRes (n : ℕ) (hn : 1 ≤ n) :
    R ⧸ maximalIdeal R ^ n →+* ResidueField R :=
  Ideal.Quotient.lift (maximalIdeal R ^ n) (IsLocalRing.residue R) fun r hr => by
    rw [IsLocalRing.residue_eq_zero_iff]
    exact Ideal.pow_le_self (by omega) hr

lemma quotToRes_mk (n : ℕ) (hn : 1 ≤ n) (r : R) :
    quotToRes R n hn (Ideal.Quotient.mk (maximalIdeal R ^ n) r) = IsLocalRing.residue R r :=
  rfl

omit [CharP (ResidueField R) p] in
lemma ghostComponent_eq_of_quotToRes_eq (hp_mem : (p : R) ∈ maximalIdeal R)
    (n : ℕ) (hn : 1 ≤ n) (w1 w2 : WittVector p (R ⧸ maximalIdeal R ^ n))
    (h : ∀ i ≤ n, quotToRes R n hn (w1.coeff i) = quotToRes R n hn (w2.coeff i)) :
    WittVector.ghostComponent n w1 = WittVector.ghostComponent n w2 := by
  rw [WittVector.ghostComponent_apply, WittVector.ghostComponent_apply,
    aeval_wittPolynomial, aeval_wittPolynomial]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases hin : i = n
  · rw [hin]
    have hp0 : ((p : R ⧸ maximalIdeal R ^ n) ^ n) = 0 := by
      have : (p : R ⧸ maximalIdeal R ^ n) ^ n =
          Ideal.Quotient.mk (maximalIdeal R ^ n) ((p : R) ^ n) := by simp
      rw [this, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow hp_mem n
    simp [hp0]
  · have hilt : i < n := by omega
    obtain ⟨a1, ha1⟩ := Ideal.Quotient.mk_surjective (w1.coeff i)
    obtain ⟨a2, ha2⟩ := Ideal.Quotient.mk_surjective (w2.coeff i)
    have hres : IsLocalRing.residue R a1 = IsLocalRing.residue R a2 := by
      have h1 := h i (by omega)
      rw [← ha1, ← ha2, quotToRes_mk, quotToRes_mk] at h1
      exact h1
    have hdiff : a1 - a2 ∈ maximalIdeal R := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hres, sub_self]
    have hpow := pow_p_pow_sub_mem R p hp_mem (n - i) hdiff
    have hterm : (p : R) ^ i * (a1 ^ (p ^ (n - i)) - a2 ^ (p ^ (n - i))) ∈ maximalIdeal R ^ n := by
      have hpi : (p : R) ^ i ∈ maximalIdeal R ^ i := Ideal.pow_mem_pow hp_mem i
      have hmul := Ideal.mul_mem_mul hpi hpow
      rw [← pow_add] at hmul
      have hge : n ≤ i + (n - i + 1) := by omega
      exact Ideal.pow_le_pow_right hge hmul
    rw [← ha1, ← ha2, ← sub_eq_zero]
    have hsub : (p : R ⧸ maximalIdeal R ^ n) ^ i *
        (Ideal.Quotient.mk (maximalIdeal R ^ n) a1) ^ (p ^ (n - i)) -
        (p : R ⧸ maximalIdeal R ^ n) ^ i *
        (Ideal.Quotient.mk (maximalIdeal R ^ n) a2) ^ (p ^ (n - i)) =
        Ideal.Quotient.mk (maximalIdeal R ^ n)
          ((p : R) ^ i * (a1 ^ (p ^ (n - i)) - a2 ^ (p ^ (n - i)))) := by
      simp [map_mul, map_sub, map_pow, mul_sub]
    rw [hsub, Ideal.Quotient.eq_zero_iff_mem]
    exact hterm

noncomputable def liftWitt (n : ℕ) (z : WittVector p (ResidueField R)) :
    WittVector p (R ⧸ maximalIdeal R ^ n) :=
  WittVector.mk p fun i => Ideal.Quotient.mk (maximalIdeal R ^ n) (secR R (z.coeff i))

omit [CharP (ResidueField R) p] in
lemma map_quotToRes_liftWitt (n : ℕ) (hn : 1 ≤ n) (z : WittVector p (ResidueField R)) :
    WittVector.map (quotToRes R n hn) (liftWitt R p n z) = z := by
  ext i
  simp [liftWitt, quotToRes_mk, residue_secR]

noncomputable def psiMod (hp_mem : (p : R) ∈ maximalIdeal R) (n : ℕ) :
    WittVector p (ResidueField R) →+* R ⧸ maximalIdeal R ^ n :=
  if hn : 1 ≤ n then
    { toFun := fun z => WittVector.ghostComponent n (liftWitt R p n z)
      map_one' := by
        have h1 : WittVector.ghostComponent n (liftWitt R p n 1) =
            WittVector.ghostComponent n (1 : WittVector p (R ⧸ maximalIdeal R ^ n)) := by
          refine ghostComponent_eq_of_quotToRes_eq R p hp_mem n hn _ _ fun i _ => ?_
          rw [← WittVector.map_coeff, ← WittVector.map_coeff, map_quotToRes_liftWitt, map_one]
        rw [h1, map_one]
      map_mul' := fun z1 z2 => by
        have hmul : WittVector.ghostComponent n (liftWitt R p n (z1 * z2)) =
            WittVector.ghostComponent n (liftWitt R p n z1 * liftWitt R p n z2) := by
          refine ghostComponent_eq_of_quotToRes_eq R p hp_mem n hn _ _ fun i _ => ?_
          rw [← WittVector.map_coeff, ← WittVector.map_coeff, map_quotToRes_liftWitt,
            map_mul, map_quotToRes_liftWitt, map_quotToRes_liftWitt]
        rw [hmul, map_mul]
      map_zero' := by
        have h0 : WittVector.ghostComponent n (liftWitt R p n 0) =
            WittVector.ghostComponent n (0 : WittVector p (R ⧸ maximalIdeal R ^ n)) := by
          refine ghostComponent_eq_of_quotToRes_eq R p hp_mem n hn _ _ fun i _ => ?_
          rw [← WittVector.map_coeff, ← WittVector.map_coeff, map_quotToRes_liftWitt, map_zero]
        rw [h0, map_zero]
      map_add' := fun z1 z2 => by
        have hadd : WittVector.ghostComponent n (liftWitt R p n (z1 + z2)) =
            WittVector.ghostComponent n (liftWitt R p n z1 + liftWitt R p n z2) := by
          refine ghostComponent_eq_of_quotToRes_eq R p hp_mem n hn _ _ fun i _ => ?_
          rw [← WittVector.map_coeff, ← WittVector.map_coeff, map_quotToRes_liftWitt,
            map_add, map_quotToRes_liftWitt, map_quotToRes_liftWitt]
        rw [hadd, map_add] }
  else
    have hn0 : n = 0 := by omega
    have : Subsingleton (R ⧸ maximalIdeal R ^ n) := by
      rw [hn0, pow_zero]
      exact Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
    { toFun := fun _ => 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ => Subsingleton.elim _ _ }

omit [CharP (ResidueField R) p] in
lemma psiMod_eq_ghostComponent_of_lift (hp_mem : (p : R) ∈ maximalIdeal R)
    (n : ℕ) (hn : 1 ≤ n) (z : WittVector p (ResidueField R))
    (w : WittVector p (R ⧸ maximalIdeal R ^ n))
    (hw : WittVector.map (quotToRes R n hn) w = z) :
    psiMod R p hp_mem n z = WittVector.ghostComponent n w := by
  simp only [psiMod, dif_pos hn, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  refine ghostComponent_eq_of_quotToRes_eq R p hp_mem n hn _ _ fun i _ => ?_
  rw [← WittVector.map_coeff, ← WittVector.map_coeff, map_quotToRes_liftWitt, hw]

omit [CharP (ResidueField R) p] in
lemma psiMod_teichmuller (hp_mem : (p : R) ∈ maximalIdeal R) (n : ℕ)
    (a : ResidueField R) :
    psiMod R p hp_mem n (WittVector.teichmuller p a) =
      (Ideal.Quotient.mk (maximalIdeal R ^ n) (secR R a)) ^ (p ^ n) := by
  by_cases hn : 1 ≤ n
  · rw [psiMod_eq_ghostComponent_of_lift R p hp_mem n hn _
      (WittVector.teichmuller p (Ideal.Quotient.mk (maximalIdeal R ^ n) (secR R a)))]
    · exact WittVector.ghostComponent_teichmuller p _ n
    · rw [WittVector.map_teichmuller, quotToRes_mk, residue_secR]
  · have hn0 : n = 0 := by omega
    have : Subsingleton (R ⧸ maximalIdeal R ^ n) := by
      rw [hn0, pow_zero]
      exact Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
    exact Subsingleton.elim _ _

omit [CharP (ResidueField R) p] in
lemma psiMod_factor (hp_mem : (p : R) ∈ maximalIdeal R) (n : ℕ)
    (z : WittVector p (ResidueField R)) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right n.le_succ) (psiMod R p hp_mem (n + 1) z) =
      psiMod R p hp_mem n (WittVector.frobenius z) := by
  by_cases hn : 1 ≤ n
  · let fac : R ⧸ maximalIdeal R ^ (n + 1) →+* R ⧸ maximalIdeal R ^ n :=
      Ideal.Quotient.factor (Ideal.pow_le_pow_right n.le_succ)
    have h1 : psiMod R p hp_mem (n + 1) z = WittVector.ghostComponent (n + 1) (liftWitt R p (n + 1) z) := by
      simp [psiMod]
    rw [h1, map_ghostComponent_eq, ← WittVector.ghostComponent_frobenius]
    symm
    refine psiMod_eq_ghostComponent_of_lift R p hp_mem n hn _ _ ?_
    have hcomm : (quotToRes R n hn).comp fac = quotToRes R (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) := by
      ext r; rfl
    have hmap_frob : WittVector.map (quotToRes R n hn)
        (WittVector.frobenius (WittVector.map fac (liftWitt R p (n + 1) z))) =
        WittVector.frobenius (WittVector.map (quotToRes R n hn) (WittVector.map fac (liftWitt R p (n + 1) z))) := by
      ext i
      simp only [WittVector.map_coeff, WittVector.coeff_frobenius]
      let u := WittVector.map fac (liftWitt R p (n + 1) z)
      have heval : ∀ P : MvPolynomial ℕ ℤ,
          quotToRes R n hn (MvPolynomial.aeval u.coeff P) =
          MvPolynomial.aeval (fun j => quotToRes R n hn (u.coeff j)) P := by
        intro P
        refine MvPolynomial.induction_on (motive := fun P =>
          quotToRes R n hn (MvPolynomial.aeval u.coeff P) =
          MvPolynomial.aeval (fun j => quotToRes R n hn (u.coeff j)) P) P ?_ ?_ ?_
        · intro c; simp
        · intro P1 P2 h1 h2; simp [h1, h2]
        · intro P1 m ih; simp [ih]
      exact heval (WittVector.frobeniusPoly p i)
    have hmap_comp : WittVector.map (quotToRes R n hn) (WittVector.map fac (liftWitt R p (n + 1) z)) =
        WittVector.map (quotToRes R (n + 1) (Nat.succ_le_succ (Nat.zero_le n))) (liftWitt R p (n + 1) z) := by
      ext i
      simp only [WittVector.map_coeff]
      simpa only [RingHom.comp_apply] using RingHom.congr_fun hcomm ((liftWitt R p (n + 1) z).coeff i)
    change WittVector.map (quotToRes R n hn)
        (WittVector.frobenius (WittVector.map fac (liftWitt R p (n + 1) z))) = WittVector.frobenius z
    rw [hmap_frob, hmap_comp, map_quotToRes_liftWitt]
  · have hn0 : n = 0 := by omega
    have : Subsingleton (R ⧸ maximalIdeal R ^ n) := by
      rw [hn0, pow_zero]
      exact Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
    exact Subsingleton.elim _ _

omit [CharP (ResidueField R) p] in
lemma psiMod_verschiebung (hp_mem : (p : R) ∈ maximalIdeal R) (n : ℕ)
    (z : WittVector p (ResidueField R)) (y : R)
    (hy : Ideal.Quotient.mk (maximalIdeal R ^ n) y = psiMod R p hp_mem n z) :
    Ideal.Quotient.mk (maximalIdeal R ^ (n + 1)) ((p : R) * y) =
      psiMod R p hp_mem (n + 1) (WittVector.verschiebung z) := by
  by_cases hn : 1 ≤ n
  · let w : WittVector p (R ⧸ maximalIdeal R ^ (n + 1)) := liftWitt R p (n + 1) z
    have hV : psiMod R p hp_mem (n + 1) (WittVector.verschiebung z) =
        WittVector.ghostComponent (n + 1) (WittVector.verschiebung w) := by
      refine psiMod_eq_ghostComponent_of_lift R p hp_mem (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) _ _ ?_
      rw [WittVector.map_verschiebung, map_quotToRes_liftWitt]
    rw [hV, WittVector.ghostComponent_verschiebung]
    obtain ⟨y0, hy0⟩ := Ideal.Quotient.mk_surjective (WittVector.ghostComponent n w)
    have hy0_mod : Ideal.Quotient.mk (maximalIdeal R ^ n) y0 = psiMod R p hp_mem n z := by
      let fac : R ⧸ maximalIdeal R ^ (n + 1) →+* R ⧸ maximalIdeal R ^ n :=
        Ideal.Quotient.factor (Ideal.pow_le_pow_right n.le_succ)
      have hfac : fac (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1)) y0) =
          Ideal.Quotient.mk (maximalIdeal R ^ n) y0 := rfl
      rw [← hfac, hy0, map_ghostComponent_eq]
      symm
      refine psiMod_eq_ghostComponent_of_lift R p hp_mem n hn z (WittVector.map fac w) ?_
      have hcomm : (quotToRes R n hn).comp fac = quotToRes R (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) := by
        ext r; rfl
      have hmap_comp : WittVector.map (quotToRes R n hn) (WittVector.map fac w) =
          WittVector.map (quotToRes R (n + 1) (Nat.succ_le_succ (Nat.zero_le n))) w := by
        ext i
        simp only [WittVector.map_coeff]
        simpa only [RingHom.comp_apply] using RingHom.congr_fun hcomm (w.coeff i)
      rw [hmap_comp, map_quotToRes_liftWitt]
    have hdiff_mn : y - y0 ∈ maximalIdeal R ^ n := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hy, hy0_mod, sub_self]
    have hp_diff : (p : R) * (y - y0) ∈ maximalIdeal R ^ (n + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul hp_mem hdiff_mn
    rw [← hy0, ← map_natCast (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1))) p, ← map_mul,
      ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    simpa [mul_sub] using hp_diff
  · have hn0 : n = 0 := by omega
    subst hn0
    have h1 : Ideal.Quotient.mk (maximalIdeal R ^ 1) ((p : R) * y) = 0 := by
      rw [pow_one, Ideal.Quotient.eq_zero_iff_mem]
      exact (maximalIdeal R).mul_mem_right y hp_mem
    have h2 : psiMod R p hp_mem 1 (WittVector.verschiebung z) = 0 := by
      have hV : psiMod R p hp_mem 1 (WittVector.verschiebung z) =
          WittVector.ghostComponent 1 (WittVector.verschiebung (liftWitt R p 1 z)) := by
        refine psiMod_eq_ghostComponent_of_lift R p hp_mem 1 le_rfl _ _ ?_
        rw [WittVector.map_verschiebung, map_quotToRes_liftWitt]
      rw [hV, WittVector.ghostComponent_verschiebung]
      have hp0 : (p : R ⧸ maximalIdeal R ^ 1) = 0 := by
        rw [← map_natCast (Ideal.Quotient.mk (maximalIdeal R ^ 1)) p, Ideal.Quotient.eq_zero_iff_mem, pow_one]
        exact hp_mem
      rw [hp0, zero_mul]
    rw [h1, h2]

noncomputable def rMonom (B : Set (ResidueField R)) (n : ℕ) (e : B →₀ ℕ) :
    R ⧸ maximalIdeal R ^ n :=
  e.prod fun b m => (Ideal.Quotient.mk (maximalIdeal R ^ n) (secR R b.1)) ^ m

lemma rMonom_zero (B : Set (ResidueField R)) (n : ℕ) : rMonom R B n 0 = 1 := by
  simp [rMonom]

lemma rMonom_add (B : Set (ResidueField R)) (n : ℕ) (e1 e2 : B →₀ ℕ) :
    rMonom R B n (e1 + e2) = rMonom R B n e1 * rMonom R B n e2 := by
  simp only [rMonom]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

omit [CharP (ResidueField R) p] in
lemma rMonom_pow_mul (hp_mem : (p : R) ∈ maximalIdeal R) (B : Set (ResidueField R))
    (n : ℕ) (q : B →₀ ℕ) :
    rMonom R B n ((p ^ n) • q) =
      psiMod R p hp_mem n (q.prod fun b m => WittVector.teichmuller p (b : ResidueField R) ^ m) := by
  classical
  have h1 : rMonom R B n ((p ^ n) • q) = (rMonom R B n q) ^ (p ^ n) := by
    simp only [rMonom, Finsupp.prod]
    have hsupp : ((p ^ n) • q).support = q.support := by
      ext b
      simp only [Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero,
        pow_ne_zero n hp.out.ne_zero, false_or]
    rw [hsupp, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun b _ => ?_
    simp only [Finsupp.smul_apply, smul_eq_mul]
    rw [mul_comm, pow_mul]
  rw [h1]
  simp only [rMonom, Finsupp.prod, map_prod, map_pow, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [psiMod_teichmuller, ← pow_mul, mul_comm, pow_mul]

lemma evalSSub_eq_zero_of_mem_p_pow (hp_mem : (p : R) ∈ maximalIdeal R)
    (B : Set (ResidueField R)) (hBindep : pIndep (ResidueField R) p B)
    (hBspan : ∀ x : ResidueField R, ∃ f : Monom (ResidueField R) p B 1 →₀ ResidueField R,
      f.sum (fun e c => c ^ p * monomVal (ResidueField R) p e) = x) :
    ∀ (n : ℕ) (f : Monom (ResidueField R) p B n →₀ WittVector p (ResidueField R)),
      f.sum (fun e z => Fpow (ResidueField R) p n z * tMonom (ResidueField R) p B e.1) ∈
        Ideal.span {(p : WittK (ResidueField R) p) ^ n} →
      f.sum (fun e z => psiMod R p hp_mem n z * rMonom R B n e.1) = 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro f _
    have : Subsingleton (R ⧸ maximalIdeal R ^ 0) := by
      rw [pow_zero]
      exact Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
    exact Subsingleton.elim _ _
  | succ n ih =>
    intro f hf
    let k := ResidueField R
    have hfp : f.sum (fun e z => Fpow k p (n + 1) z * tMonom k p B e.1) ∈
        Ideal.span {(p : WittK k p)} := by
      have hle : Ideal.span {(p : WittK k p) ^ (n + 1)} ≤ Ideal.span {(p : WittK k p)} := by
        rw [Ideal.span_singleton_le_span_singleton]
        exact dvd_pow_self _ (Nat.succ_ne_zero n)
      exact hle hf
    have hx0 : (f.sum (fun e z => Fpow k p (n + 1) z * tMonom k p B e.1)).coeff 0 = 0 :=
      (WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mp hfp
    let f0 : Monom k p B (n + 1) →₀ k := f.mapRange (fun z => z.coeff 0) (WittVector.zero_coeff p k 0)
    have hf0_sum : f0.sum (fun e c => c ^ (p ^ (n + 1)) * monomVal k p e) = 0 := by
      apply iotaK_injective k p
      rw [map_zero, ← hx0]
      change iotaK k p (f0.sum (fun e c => c ^ (p ^ (n + 1)) * monomVal k p e)) =
        WittVector.constantCoeff (f.sum (fun e z => Fpow k p (n + 1) z * tMonom k p B e.1))
      rw [Finsupp.sum_mapRange_index (fun _ => by simp [zero_pow (pow_ne_zero (n + 1) hp.out.ne_zero)])]
      rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_mul, map_mul]
      congr 1
      · exact (Fpow_coeff k p (n + 1) (f e) 0).symm
      · exact (tMonom_coeff_zero k p B e.1).symm
    have hf0_zero : f0 = 0 := (pBasis_pow_repr k p hBindep hBspan (n + 1)).1 f0 hf0_sum
    have hcoeff0 : ∀ e : Monom k p B (n + 1), (f e).coeff 0 = 0 := fun e => by
      have := congrArg (fun g : Monom k p B (n + 1) →₀ k => g e) hf0_zero
      simpa [f0] using this
    have hshift : ∀ e : Monom k p B (n + 1), f e = WittVector.verschiebung ((f e).shift 1) := fun e => by
      have h1 := WittVector.eq_iterate_verschiebung (x := f e) (n := 1) (fun i hi => by
        have : i = 0 := by omega
        subst this
        exact hcoeff0 e)
      simpa using h1
    let x' : WittK k p := f.sum (fun e z => Fpow k p n (z.shift 1) * tMonom k p B e.1)
    have hx_eq : f.sum (fun e z => Fpow k p (n + 1) z * tMonom k p B e.1) = (p : WittK k p) * x' := by
      dsimp only [x']
      rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      conv_lhs => rw [hshift e, Fpow_succ_verschiebung]
      ring
    have hx'_mem : x' ∈ Ideal.span {(p : WittK k p) ^ n} := by
      rw [hx_eq] at hf
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hf
      rw [Ideal.mem_span_singleton]
      refine ⟨w, ?_⟩
      have hmul0 : (x' - (p : WittK k p) ^ n * w) * (p : WittK k p) = 0 := by
        rw [pow_succ'] at hw
        linear_combination hw
      exact sub_eq_zero.mp (WittVector.eq_zero_of_p_mul_eq_zero _ hmul0)
    let qOf : Monom k p B (n + 1) → (B →₀ ℕ) := fun e => e.1.mapRange (· / p ^ n) (Nat.zero_div _)
    let rOf : Monom k p B (n + 1) → Monom k p B n := fun e =>
      ⟨e.1.mapRange (· % p ^ n) (Nat.zero_mod _), fun b => by
        simp only [Finsupp.mapRange_apply]
        exact Nat.mod_lt _ (pow_pos hp.out.pos n)⟩
    have he_split : ∀ e : Monom k p B (n + 1), e.1 = (p ^ n) • qOf e + (rOf e).1 := fun e => by
      ext b
      simp only [qOf, rOf, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
      exact (Nat.div_add_mod (e.1 b) (p ^ n)).symm
    let qW : Monom k p B (n + 1) → WittVector p k := fun e =>
      (qOf e).prod fun b m => WittVector.teichmuller p (b : k) ^ m
    let g : Monom k p B n →₀ WittVector p k :=
      f.sum fun e z => Finsupp.single (rOf e) (z.shift 1 * qW e)
    have hg_W : g.sum (fun r z => Fpow k p n z * tMonom k p B r.1) = x' := by
      dsimp only [g, x']
      rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])]
      refine Finsupp.sum_congr fun e _ => ?_
      rw [Finsupp.sum_single_index (by simp), map_mul, mul_assoc]
      congr 1
      rw [he_split e, tMonom_add, tMonom_pow_mul]
    have hg_R : g.sum (fun r z => psiMod R p hp_mem n z * rMonom R B n r.1) =
        f.sum (fun e z => psiMod R p hp_mem n (z.shift 1) * rMonom R B n e.1) := by
      dsimp only [g]
      rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])]
      refine Finsupp.sum_congr fun e _ => ?_
      rw [Finsupp.sum_single_index (by simp), map_mul, mul_assoc]
      congr 1
      rw [he_split e, rMonom_add, rMonom_pow_mul]
    have hIH : f.sum (fun e z => psiMod R p hp_mem n (z.shift 1) * rMonom R B n e.1) = 0 := by
      rw [← hg_R]
      exact ih g (hg_W.symm ▸ hx'_mem)
    have hlift : ∀ e : Monom k p B (n + 1), ∃ y : R,
        Ideal.Quotient.mk (maximalIdeal R ^ n) y = psiMod R p hp_mem n ((f e).shift 1) :=
      fun e => Ideal.Quotient.mk_surjective _
    let y : Monom k p B (n + 1) → R := fun e => (hlift e).choose
    have hy : ∀ e, Ideal.Quotient.mk (maximalIdeal R ^ n) (y e) = psiMod R p hp_mem n ((f e).shift 1) :=
      fun e => (hlift e).choose_spec
    let rVal : (B →₀ ℕ) → R := fun e => e.prod fun b m => secR R b.1 ^ m
    have hrVal_mk : ∀ m (e : B →₀ ℕ),
        Ideal.Quotient.mk (maximalIdeal R ^ m) (rVal e) = rMonom R B m e := fun m e => by
      simp only [rVal, rMonom, Finsupp.prod, map_prod, map_pow]
    have hsum_mem : ∑ e ∈ f.support, y e * rVal e.1 ∈ maximalIdeal R ^ n := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      have heq : ∑ e ∈ f.support, Ideal.Quotient.mk (maximalIdeal R ^ n) (y e * rVal e.1) =
          f.sum (fun e z => psiMod R p hp_mem n (z.shift 1) * rMonom R B n e.1) := by
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [map_mul, hy e, hrVal_mk]
      rw [heq, hIH]
    have hp_sum_mem : (p : R) * ∑ e ∈ f.support, y e * rVal e.1 ∈ maximalIdeal R ^ (n + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul hp_mem hsum_mem
    have hzero : Ideal.Quotient.mk (maximalIdeal R ^ (n + 1)) ((p : R) * ∑ e ∈ f.support, y e * rVal e.1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hp_sum_mem
    rw [Finset.mul_sum, map_sum] at hzero
    rw [← hzero, Finsupp.sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← mul_assoc, map_mul, hrVal_mk, hshift e, psiMod_verschiebung R p hp_mem n ((f e).shift 1) (y e) (hy e)]

lemma evalSSub_well_defined (hp_mem : (p : R) ∈ maximalIdeal R)
    (B : Set (ResidueField R)) (hBindep : pIndep (ResidueField R) p B)
    (hBspan : ∀ x : ResidueField R, ∃ f : Monom (ResidueField R) p B 1 →₀ ResidueField R,
      f.sum (fun e c => c ^ p * monomVal (ResidueField R) p e) = x)
    (n : ℕ) (f1 f2 : Monom (ResidueField R) p B n →₀ WittVector p (ResidueField R))
    (hdiff : f1.sum (fun e z => Fpow (ResidueField R) p n z * tMonom (ResidueField R) p B e.1) -
      f2.sum (fun e z => Fpow (ResidueField R) p n z * tMonom (ResidueField R) p B e.1) ∈
      Ideal.span {(p : WittK (ResidueField R) p) ^ n}) :
    f1.sum (fun e z => psiMod R p hp_mem n z * rMonom R B n e.1) =
      f2.sum (fun e z => psiMod R p hp_mem n z * rMonom R B n e.1) := by
  classical
  have hsub1 : (f1 - f2).sum (fun e z => Fpow (ResidueField R) p n z * tMonom (ResidueField R) p B e.1) =
      f1.sum (fun e z => Fpow (ResidueField R) p n z * tMonom (ResidueField R) p B e.1) -
      f2.sum (fun e z => Fpow (ResidueField R) p n z * tMonom (ResidueField R) p B e.1) := by
    rw [sub_eq_add_neg, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])]
    have hneg : (-f2).sum (fun e z => Fpow (ResidueField R) p n z * tMonom (ResidueField R) p B e.1) +
        f2.sum (fun e z => Fpow (ResidueField R) p n z * tMonom (ResidueField R) p B e.1) = 0 := by
      rw [← Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])]
      simp
    rw [eq_neg_of_add_eq_zero_left hneg, sub_eq_add_neg]
  have hsub2 : (f1 - f2).sum (fun e z => psiMod R p hp_mem n z * rMonom R B n e.1) =
      f1.sum (fun e z => psiMod R p hp_mem n z * rMonom R B n e.1) -
      f2.sum (fun e z => psiMod R p hp_mem n z * rMonom R B n e.1) := by
    rw [sub_eq_add_neg, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])]
    have hneg : (-f2).sum (fun e z => psiMod R p hp_mem n z * rMonom R B n e.1) +
        f2.sum (fun e z => psiMod R p hp_mem n z * rMonom R B n e.1) = 0 := by
      rw [← Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])]
      simp
    rw [eq_neg_of_add_eq_zero_left hneg, sub_eq_add_neg]
  have hzero := evalSSub_eq_zero_of_mem_p_pow R p hp_mem B hBindep hBspan n (f1 - f2) (hsub1.symm ▸ hdiff)
  rw [hsub2, sub_eq_zero] at hzero
  exact hzero

lemma exists_rep_for_cohen (B : Set (ResidueField R)) (n : ℕ) (hn : 1 ≤ n)
    (c : CohenRing (ResidueField R) p B) :
    ∃ f : Monom (ResidueField R) p B n →₀ WittVector p (ResidueField R),
      (c : WittK (ResidueField R) p) -
        f.sum (fun e z => Fpow (ResidueField R) p n z * tMonom (ResidueField R) p B e.1) ∈
        Ideal.span {(p : WittK (ResidueField R) p) ^ n} := by
  obtain ⟨s, hs, hcs⟩ := (mem_CohenSub_iff (ResidueField R) p B _).mp c.2 n hn
  obtain ⟨f, rfl⟩ := (mem_SSub_iff_exists_sum (ResidueField R) p B n s).mp hs
  exact ⟨f, hcs⟩

noncomputable def phiMod (hp_mem : (p : R) ∈ maximalIdeal R)
    (B : Set (ResidueField R)) (hBindep : pIndep (ResidueField R) p B)
    (hBspan : ∀ x : ResidueField R, ∃ f : Monom (ResidueField R) p B 1 →₀ ResidueField R,
      f.sum (fun e c => c ^ p * monomVal (ResidueField R) p e) = x)
    (n : ℕ) : CohenRing (ResidueField R) p B →+* R ⧸ maximalIdeal R ^ n :=
  if hn : 1 ≤ n then
    let evalRep : (Monom (ResidueField R) p B n →₀ WittVector p (ResidueField R)) →
        R ⧸ maximalIdeal R ^ n :=
      fun f => f.sum (fun e z => psiMod R p hp_mem n z * rMonom R B n e.1)
    let evalW : (Monom (ResidueField R) p B n →₀ WittVector p (ResidueField R)) →
        WittK (ResidueField R) p :=
      fun f => f.sum (fun e z => Fpow (ResidueField R) p n z * tMonom (ResidueField R) p B e.1)
    let toF : CohenRing (ResidueField R) p B → R ⧸ maximalIdeal R ^ n :=
      fun c => evalRep (exists_rep_for_cohen R p B n hn c).choose
    have hchar : ∀ (c : CohenRing (ResidueField R) p B)
        (f : Monom (ResidueField R) p B n →₀ WittVector p (ResidueField R)),
        (c : WittK (ResidueField R) p) - evalW f ∈ Ideal.span {(p : WittK (ResidueField R) p) ^ n} →
        toF c = evalRep f := fun c f hf => by
      refine evalSSub_well_defined R p hp_mem B hBindep hBspan n _ f ?_
      have hch := (exists_rep_for_cohen R p B n hn c).choose_spec
      have : evalW (exists_rep_for_cohen R p B n hn c).choose - evalW f =
          ((c : WittK (ResidueField R) p) - evalW f) -
          ((c : WittK (ResidueField R) p) - evalW (exists_rep_for_cohen R p B n hn c).choose) := by ring
      rw [this]
      exact Ideal.sub_mem _ hf hch
    { toFun := toF
      map_one' := by
        let e0 : Monom (ResidueField R) p B n := ⟨0, fun _ => pow_pos hp.out.pos n⟩
        have h1 : toF 1 = evalRep (Finsupp.single e0 1) := by
          refine hchar 1 (Finsupp.single e0 1) ?_
          dsimp only [evalW]
          rw [Finsupp.sum_single_index (by simp), map_one, one_mul, tMonom_zero]
          simp
        rw [h1]
        dsimp only [evalRep]
        rw [Finsupp.sum_single_index (by simp), map_one, one_mul, rMonom_zero]
      map_zero' := by
        have h0 : toF 0 = evalRep 0 := by
          refine hchar 0 0 ?_
          simp [evalW]
        rw [h0]
        simp [evalRep]
      map_add' := fun c1 c2 => by
        classical
        let f1 := (exists_rep_for_cohen R p B n hn c1).choose
        let f2 := (exists_rep_for_cohen R p B n hn c2).choose
        have hf1 := (exists_rep_for_cohen R p B n hn c1).choose_spec
        have hf2 := (exists_rep_for_cohen R p B n hn c2).choose_spec
        have hadd : toF (c1 + c2) = evalRep (f1 + f2) := by
          refine hchar (c1 + c2) (f1 + f2) ?_
          have hW : evalW (f1 + f2) = evalW f1 + evalW f2 :=
            Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])
          rw [hW]
          have : ((c1 + c2 : CohenRing (ResidueField R) p B) : WittK (ResidueField R) p) -
              (evalW f1 + evalW f2) = ((c1 : WittK (ResidueField R) p) - evalW f1) +
              ((c2 : WittK (ResidueField R) p) - evalW f2) := by
            push_cast; ring
          rw [this]
          exact Ideal.add_mem _ hf1 hf2
        rw [hadd]
        exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])
      map_mul' := fun c1 c2 => by
        classical
        let f1 := (exists_rep_for_cohen R p B n hn c1).choose
        let f2 := (exists_rep_for_cohen R p B n hn c2).choose
        have hf1 := (exists_rep_for_cohen R p B n hn c1).choose_spec
        have hf2 := (exists_rep_for_cohen R p B n hn c2).choose_spec
        let qOf : Monom (ResidueField R) p B n → Monom (ResidueField R) p B n → (B →₀ ℕ) :=
          fun e1 e2 => (e1.1 + e2.1).mapRange (· / p ^ n) (Nat.zero_div _)
        let rOf : Monom (ResidueField R) p B n → Monom (ResidueField R) p B n → Monom (ResidueField R) p B n :=
          fun e1 e2 => ⟨(e1.1 + e2.1).mapRange (· % p ^ n) (Nat.zero_mod _), fun b => by
            simp only [Finsupp.mapRange_apply]
            exact Nat.mod_lt _ (pow_pos hp.out.pos n)⟩
        have hsplit : ∀ e1 e2, e1.1 + e2.1 = (p ^ n) • qOf e1 e2 + (rOf e1 e2).1 := fun e1 e2 => by
          ext b
          simp only [qOf, rOf, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
          exact (Nat.div_add_mod (e1.1 b + e2.1 b) (p ^ n)).symm
        let qW : Monom (ResidueField R) p B n → Monom (ResidueField R) p B n → WittVector p (ResidueField R) :=
          fun e1 e2 => (qOf e1 e2).prod fun b m => WittVector.teichmuller p (b : ResidueField R) ^ m
        let fProd : Monom (ResidueField R) p B n →₀ WittVector p (ResidueField R) :=
          f1.sum fun e1 z1 => f2.sum fun e2 z2 => Finsupp.single (rOf e1 e2) (z1 * z2 * qW e1 e2)
        have hW_prod : evalW fProd = evalW f1 * evalW f2 := by
          dsimp only [evalW, fProd]
          rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])]
          rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e1 _ => ?_
          rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])]
          rw [Finsupp.sum]
          conv_rhs => rw [Finsupp.sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e2 _ => ?_
          rw [Finsupp.sum_single_index (by simp)]
          have ht : tMonom (ResidueField R) p B e1.1 * tMonom (ResidueField R) p B e2.1 =
              Fpow (ResidueField R) p n (qW e1 e2) * tMonom (ResidueField R) p B (rOf e1 e2).1 := by
            rw [← tMonom_add, hsplit e1 e2, tMonom_add, tMonom_pow_mul]
          calc Fpow (ResidueField R) p n (f1 e1 * f2 e2 * qW e1 e2) * tMonom (ResidueField R) p B (rOf e1 e2).1
              = Fpow (ResidueField R) p n (f1 e1) * Fpow (ResidueField R) p n (f2 e2) *
                (Fpow (ResidueField R) p n (qW e1 e2) * tMonom (ResidueField R) p B (rOf e1 e2).1) := by
                  simp only [map_mul]; ring
            _ = Fpow (ResidueField R) p n (f1 e1) * Fpow (ResidueField R) p n (f2 e2) *
                (tMonom (ResidueField R) p B e1.1 * tMonom (ResidueField R) p B e2.1) := by rw [ht]
            _ = (Fpow (ResidueField R) p n (f1 e1) * tMonom (ResidueField R) p B e1.1) *
                (Fpow (ResidueField R) p n (f2 e2) * tMonom (ResidueField R) p B e2.1) := by ring
        have hR_prod : evalRep fProd = evalRep f1 * evalRep f2 := by
          dsimp only [evalRep, fProd]
          rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])]
          rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e1 _ => ?_
          rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])]
          rw [Finsupp.sum]
          conv_rhs => rw [Finsupp.sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e2 _ => ?_
          rw [Finsupp.sum_single_index (by simp)]
          have hr : rMonom R B n e1.1 * rMonom R B n e2.1 =
              psiMod R p hp_mem n (qW e1 e2) * rMonom R B n (rOf e1 e2).1 := by
            rw [← rMonom_add, hsplit e1 e2, rMonom_add, rMonom_pow_mul]
          calc psiMod R p hp_mem n (f1 e1 * f2 e2 * qW e1 e2) * rMonom R B n (rOf e1 e2).1
              = psiMod R p hp_mem n (f1 e1) * psiMod R p hp_mem n (f2 e2) *
                (psiMod R p hp_mem n (qW e1 e2) * rMonom R B n (rOf e1 e2).1) := by
                  simp only [map_mul]; ring
            _ = psiMod R p hp_mem n (f1 e1) * psiMod R p hp_mem n (f2 e2) *
                (rMonom R B n e1.1 * rMonom R B n e2.1) := by rw [hr]
            _ = (psiMod R p hp_mem n (f1 e1) * rMonom R B n e1.1) *
                (psiMod R p hp_mem n (f2 e2) * rMonom R B n e2.1) := by ring
        have hmul : toF (c1 * c2) = evalRep fProd := by
          refine hchar (c1 * c2) fProd ?_
          rw [hW_prod]
          have : ((c1 * c2 : CohenRing (ResidueField R) p B) : WittK (ResidueField R) p) -
              evalW f1 * evalW f2 =
              ((c1 : WittK (ResidueField R) p) - evalW f1) * (c2 : WittK (ResidueField R) p) +
              evalW f1 * ((c2 : WittK (ResidueField R) p) - evalW f2) := by
            push_cast; ring
          rw [this]
          exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hf1) (Ideal.mul_mem_left _ _ hf2)
        rw [hmul, hR_prod] }
  else
    have hn0 : n = 0 := by omega
    have : Subsingleton (R ⧸ maximalIdeal R ^ n) := by
      rw [hn0, pow_zero]
      exact Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
    { toFun := fun _ => 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ => Subsingleton.elim _ _ }

lemma phiMod_eq_eval (hp_mem : (p : R) ∈ maximalIdeal R)
    (B : Set (ResidueField R)) (hBindep : pIndep (ResidueField R) p B)
    (hBspan : ∀ x : ResidueField R, ∃ f : Monom (ResidueField R) p B 1 →₀ ResidueField R,
      f.sum (fun e c => c ^ p * monomVal (ResidueField R) p e) = x)
    (n : ℕ) (hn : 1 ≤ n) (c : CohenRing (ResidueField R) p B)
    (f : Monom (ResidueField R) p B n →₀ WittVector p (ResidueField R))
    (hf : (c : WittK (ResidueField R) p) -
      f.sum (fun e z => Fpow (ResidueField R) p n z * tMonom (ResidueField R) p B e.1) ∈
      Ideal.span {(p : WittK (ResidueField R) p) ^ n}) :
    phiMod R p hp_mem B hBindep hBspan n c =
      f.sum (fun e z => psiMod R p hp_mem n z * rMonom R B n e.1) := by
  simp only [phiMod, dif_pos hn, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  refine evalSSub_well_defined R p hp_mem B hBindep hBspan n _ f ?_
  have hch := (exists_rep_for_cohen R p B n hn c).choose_spec
  have hsub : (exists_rep_for_cohen R p B n hn c).choose.sum
        (fun e z => Fpow (ResidueField R) p n z * tMonom (ResidueField R) p B e.1) -
      f.sum (fun e z => Fpow (ResidueField R) p n z * tMonom (ResidueField R) p B e.1) =
      ((c : WittK (ResidueField R) p) -
        f.sum (fun e z => Fpow (ResidueField R) p n z * tMonom (ResidueField R) p B e.1)) -
      ((c : WittK (ResidueField R) p) -
        (exists_rep_for_cohen R p B n hn c).choose.sum
          (fun e z => Fpow (ResidueField R) p n z * tMonom (ResidueField R) p B e.1)) := by ring
  rw [hsub]
  exact Ideal.sub_mem _ hf hch

lemma phiMod_compat (hp_mem : (p : R) ∈ maximalIdeal R)
    (B : Set (ResidueField R)) (hBindep : pIndep (ResidueField R) p B)
    (hBspan : ∀ x : ResidueField R, ∃ f : Monom (ResidueField R) p B 1 →₀ ResidueField R,
      f.sum (fun e c => c ^ p * monomVal (ResidueField R) p e) = x)
    (n : ℕ) (c : CohenRing (ResidueField R) p B) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right n.le_succ)
        (phiMod R p hp_mem B hBindep hBspan (n + 1) c) =
      phiMod R p hp_mem B hBindep hBspan n c := by
  classical
  by_cases hn : 1 ≤ n
  · obtain ⟨f, hf⟩ := exists_rep_for_cohen R p B (n + 1) (by omega) c
    have h1 := phiMod_eq_eval R p hp_mem B hBindep hBspan (n + 1) (by omega) c f hf
    let qOf : Monom (ResidueField R) p B (n + 1) → (B →₀ ℕ) :=
      fun e => e.1.mapRange (· / p ^ n) (Nat.zero_div _)
    let rOf : Monom (ResidueField R) p B (n + 1) → Monom (ResidueField R) p B n := fun e =>
      ⟨e.1.mapRange (· % p ^ n) (Nat.zero_mod _), fun b => by
        simp only [Finsupp.mapRange_apply]
        exact Nat.mod_lt _ (pow_pos hp.out.pos n)⟩
    have hsplit : ∀ e : Monom (ResidueField R) p B (n + 1), e.1 = (p ^ n) • qOf e + (rOf e).1 := fun e => by
      ext b
      simp only [qOf, rOf, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
      exact (Nat.div_add_mod (e.1 b) (p ^ n)).symm
    let qW : Monom (ResidueField R) p B (n + 1) → WittVector p (ResidueField R) := fun e =>
      (qOf e).prod fun b m => WittVector.teichmuller p (b : ResidueField R) ^ m
    let g : Monom (ResidueField R) p B n →₀ WittVector p (ResidueField R) :=
      f.sum fun e z => Finsupp.single (rOf e) (WittVector.frobenius z * qW e)
    have hg_W : g.sum (fun r z => Fpow (ResidueField R) p n z * tMonom (ResidueField R) p B r.1) =
        f.sum (fun e z => Fpow (ResidueField R) p (n + 1) z * tMonom (ResidueField R) p B e.1) := by
      dsimp only [g]
      rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])]
      refine Finsupp.sum_congr fun e _ => ?_
      rw [Finsupp.sum_single_index (by simp), map_mul, mul_assoc, ← Fpow_succ_eq]
      congr 1
      rw [hsplit e, tMonom_add, tMonom_pow_mul]
    have hle : Ideal.span {(p : WittK (ResidueField R) p) ^ (n + 1)} ≤
        Ideal.span {(p : WittK (ResidueField R) p) ^ n} := by
      rw [Ideal.span_singleton_le_span_singleton]
      exact pow_dvd_pow _ n.le_succ
    have h2 := phiMod_eq_eval R p hp_mem B hBindep hBspan n hn c g (hg_W.symm ▸ hle hf)
    rw [h1, h2]
    dsimp only [g]
    rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])]
    rw [Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finsupp.sum_single_index (by simp), map_mul, psiMod_factor, map_mul, mul_assoc]
    congr 1
    have hfac_r : Ideal.Quotient.factor (Ideal.pow_le_pow_right n.le_succ) (rMonom R B (n + 1) e.1) =
        rMonom R B n e.1 := by
      simp only [rMonom, Finsupp.prod, map_prod, map_pow]
      rfl
    rw [hfac_r, hsplit e, rMonom_add, rMonom_pow_mul]
  · have hn0 : n = 0 := by omega
    have : Subsingleton (R ⧸ maximalIdeal R ^ n) := by
      rw [hn0, pow_zero]
      exact Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
    exact Subsingleton.elim _ _

lemma phiMod_one_eq_cohenToK (hp_mem : (p : R) ∈ maximalIdeal R)
    (B : Set (ResidueField R)) (hBindep : pIndep (ResidueField R) p B)
    (hBspan : ∀ x : ResidueField R, ∃ f : Monom (ResidueField R) p B 1 →₀ ResidueField R,
      f.sum (fun e c => c ^ p * monomVal (ResidueField R) p e) = x)
    (c : CohenRing (ResidueField R) p B) :
    quotToRes R 1 le_rfl (phiMod R p hp_mem B hBindep hBspan 1 c) =
      cohenToK (ResidueField R) p B c := by
  obtain ⟨f, hf⟩ := exists_rep_for_cohen R p B 1 le_rfl c
  rw [phiMod_eq_eval R p hp_mem B hBindep hBspan 1 le_rfl c f hf]
  apply iotaK_injective (ResidueField R) p
  rw [iotaK_cohenToK]
  have hdiff := (WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mp (by simpa using hf)
  rw [← WittVector.constantCoeff_apply, map_sub, sub_eq_zero] at hdiff
  simp only [WittVector.constantCoeff_apply] at hdiff
  rw [hdiff]
  change iotaK (ResidueField R) p (quotToRes R 1 le_rfl _) =
    WittVector.constantCoeff (f.sum (fun e z => Fpow (ResidueField R) p 1 z * tMonom (ResidueField R) p B e.1))
  rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, map_mul, map_mul]
  congr 1
  · have hpsi1 : quotToRes R 1 le_rfl (psiMod R p hp_mem 1 (f e)) = ((f e).coeff 0) ^ p := by
      have h1 : psiMod R p hp_mem 1 (f e) = WittVector.ghostComponent 1 (liftWitt R p 1 (f e)) := by
        simp [psiMod]
      rw [h1, WittVector.ghostComponent_apply, aeval_wittPolynomial]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul,
        tsub_zero, pow_one, tsub_self]
      rw [map_add, map_mul, map_pow, map_natCast]
      have hp0 : (p : ResidueField R) = 0 := CharP.cast_eq_zero (ResidueField R) p
      rw [hp0, zero_mul, add_zero]
      simp [liftWitt, quotToRes_mk, residue_secR]
    rw [hpsi1, WittVector.constantCoeff_apply, Fpow_coeff, pow_one]
  · have hr1 : quotToRes R 1 le_rfl (rMonom R B 1 e.1) = monomVal (ResidueField R) p e := by
      simp only [rMonom, monomVal, Finsupp.prod, map_prod, map_pow]
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [quotToRes_mk, residue_secR]
    rw [hr1, WittVector.constantCoeff_apply, tMonom_coeff_zero]
    rfl

lemma exists_cohenMapToR [IsAdicComplete (maximalIdeal R) R]
    (hp_mem : (p : R) ∈ maximalIdeal R)
    (B : Set (ResidueField R)) (hBindep : pIndep (ResidueField R) p B)
    (hBspan : ∀ x : ResidueField R, ∃ f : Monom (ResidueField R) p B 1 →₀ ResidueField R,
      f.sum (fun e c => c ^ p * monomVal (ResidueField R) p e) = x) :
    ∃ phi : CohenRing (ResidueField R) p B →+* R,
      ∀ c, IsLocalRing.residue R (phi c) = cohenToK (ResidueField R) p B c := by
  let liftVal : CohenRing (ResidueField R) p B → ℕ → R :=
    fun c n => (Ideal.Quotient.mk_surjective (phiMod R p hp_mem B hBindep hBspan n c)).choose
  have hliftVal : ∀ c n,
      Ideal.Quotient.mk (maximalIdeal R ^ n) (liftVal c n) = phiMod R p hp_mem B hBindep hBspan n c :=
    fun c n => (Ideal.Quotient.mk_surjective (phiMod R p hp_mem B hBindep hBspan n c)).choose_spec
  have hcauchy : ∀ c {m n : ℕ}, m ≤ n →
      liftVal c m ≡ liftVal c n [SMOD (maximalIdeal R ^ m • (⊤ : Submodule R R))] := by
    intro c m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
      sub_eq_zero, hliftVal c m]
    have hfac : ∀ {a b : ℕ} (hab : a ≤ b),
        Ideal.Quotient.factor (Ideal.pow_le_pow_right hab)
          (phiMod R p hp_mem B hBindep hBspan b c) =
        phiMod R p hp_mem B hBindep hBspan a c := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ b hab ih =>
        rw [← Ideal.Quotient.factor_comp_apply (Ideal.pow_le_pow_right b.le_succ)
          (Ideal.pow_le_pow_right hab), phiMod_compat, ih]
    rw [← hfac hmn, ← hliftVal c n]
    rfl
  let toF : CohenRing (ResidueField R) p B → R :=
    fun c => (IsPrecomplete.prec' (I := maximalIdeal R) (M := R) (liftVal c) (hcauchy c)).choose
  have htoF_mod : ∀ c n,
      Ideal.Quotient.mk (maximalIdeal R ^ n) (toF c) = phiMod R p hp_mem B hBindep hBspan n c := by
    intro c n
    have hL := (IsPrecomplete.prec' (I := maximalIdeal R) (M := R) (liftVal c) (hcauchy c)).choose_spec n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hL
    have hsub : Ideal.Quotient.mk (maximalIdeal R ^ n) (liftVal c n - toF c) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hL
    rw [map_sub, sub_eq_zero, hliftVal c n] at hsub
    exact hsub.symm
  let phi : CohenRing (ResidueField R) p B →+* R :=
    { toFun := toF
      map_one' := by
        refine sub_eq_zero.mp (IsHausdorff.haus' (I := maximalIdeal R) (M := R) (toF 1 - 1) fun n => ?_)
        rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
          htoF_mod, map_one, map_one, sub_self]
      map_zero' := by
        refine IsHausdorff.haus' (I := maximalIdeal R) (M := R) (toF 0) fun n => ?_
        rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq_zero_iff_mem,
          htoF_mod, map_zero]
      map_add' := fun x y => by
        refine sub_eq_zero.mp (IsHausdorff.haus' (I := maximalIdeal R) (M := R) (toF (x + y) - (toF x + toF y)) fun n => ?_)
        rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add,
          htoF_mod, htoF_mod, htoF_mod, map_add, sub_self]
      map_mul' := fun x y => by
        refine sub_eq_zero.mp (IsHausdorff.haus' (I := maximalIdeal R) (M := R) (toF (x * y) - toF x * toF y) fun n => ?_)
        rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
          htoF_mod, htoF_mod, htoF_mod, map_mul, sub_self] }
  refine ⟨phi, fun c => ?_⟩
  rw [← quotToRes_mk R 1 le_rfl]
  change quotToRes R 1 le_rfl (Ideal.Quotient.mk (maximalIdeal R ^ 1) (toF c)) = _
  rw [htoF_mod c 1]
  exact phiMod_one_eq_cohenToK R p hp_mem B hBindep hBspan c

end CohenRingMap

section IteratedPowerSeries

lemma powerSeries_mem_maximalIdeal_iff {A : Type*} [CommRing A] [IsLocalRing A]
    (f : PowerSeries A) :
    f ∈ maximalIdeal (PowerSeries A) ↔ PowerSeries.constantCoeff f ∈ maximalIdeal A := by
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]

lemma powerSeries_X_mem_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A] :
    (PowerSeries.X : PowerSeries A) ∈ maximalIdeal (PowerSeries A) := by
  rw [powerSeries_mem_maximalIdeal_iff, PowerSeries.constantCoeff_X]
  exact (maximalIdeal A).zero_mem

lemma powerSeries_map_constantCoeff_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A] :
    (maximalIdeal (PowerSeries A)).map PowerSeries.constantCoeff = maximalIdeal A := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf
    exact (powerSeries_mem_maximalIdeal_iff f).mp hf
  · intro a ha
    have hCa : PowerSeries.C a ∈ maximalIdeal (PowerSeries A) := by
      rw [powerSeries_mem_maximalIdeal_iff, PowerSeries.constantCoeff_C]
      exact ha
    have := Ideal.mem_map_of_mem PowerSeries.constantCoeff hCa
    simpa using this

lemma powerSeries_mem_span_X_pow_of_coeff_zero {A : Type*} [CommRing A] :
    ∀ (k : ℕ) (f : PowerSeries A),
      (∀ i < k, PowerSeries.coeff i f = 0) → f ∈ Ideal.span {(PowerSeries.X : PowerSeries A) ^ k} := by
  intro k
  induction k with
  | zero =>
    intro f _
    simp
  | succ k ih =>
    intro f hf
    have hf0 : PowerSeries.constantCoeff f = 0 := by
      have := hf 0 (Nat.succ_pos k)
      simpa using this
    let g : PowerSeries A := PowerSeries.mk fun i => PowerSeries.coeff (i + 1) f
    have hfg : f = PowerSeries.X * g := by
      ext i
      cases i with
      | zero => simpa using hf0
      | succ i =>
        rw [PowerSeries.coeff_succ_X_mul]
        simp [g]
    have hg : ∀ i < k, PowerSeries.coeff i g = 0 := fun i hi => by
      simp only [g, PowerSeries.coeff_mk]
      exact hf (i + 1) (Nat.succ_lt_succ hi)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (ih g hg)
    rw [Ideal.mem_span_singleton]
    refine ⟨q, ?_⟩
    rw [hfg, hq, pow_succ']
    ring

lemma ideal_pow_mono_left {A : Type*} [CommRing A] {I J : Ideal A} (h : I ≤ J) (k : ℕ) :
    I ^ k ≤ J ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact Ideal.mul_mono ih h

lemma powerSeries_mem_maximalIdeal_pow_iff {A : Type*} [CommRing A] [IsLocalRing A] :
    ∀ (k : ℕ) (f : PowerSeries A),
      f ∈ maximalIdeal (PowerSeries A) ^ k ↔
        ∀ i < k, PowerSeries.coeff i f ∈ maximalIdeal A ^ (k - i) := by
  intro k
  induction k with
  | zero =>
    intro f
    simp
  | succ k ih =>
    intro f
    constructor
    · intro hf
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf ?_ ?_
      · intro a ha b hb i hi
        rw [PowerSeries.coeff_mul]
        refine Ideal.sum_mem _ fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        by_cases hp2 : p.2 = 0
        · have hp1 : p.1 = i := by omega
          rw [hp1, hp2]
          have hb0 : PowerSeries.coeff 0 b ∈ maximalIdeal A := by
            have := (powerSeries_mem_maximalIdeal_iff b).mp hb
            simpa using this
          by_cases hik : i < k
          · have ha1 : PowerSeries.coeff i a ∈ maximalIdeal A ^ (k - i) := (ih a).mp ha i hik
            have hmul := Ideal.mul_mem_mul ha1 hb0
            have hsub : k + 1 - i = (k - i) + 1 := by omega
            rw [hsub, pow_succ]
            exact hmul
          · have hik_eq : i = k := by omega
            rw [hik_eq]
            have hsub : k + 1 - k = 1 := by omega
            rw [hsub, pow_one]
            exact (maximalIdeal A).mul_mem_left _ hb0
        · have hp1_lt : p.1 < k := by omega
          have ha1 : PowerSeries.coeff p.1 a ∈ maximalIdeal A ^ (k - p.1) := (ih a).mp ha p.1 hp1_lt
          have hle : k + 1 - i ≤ k - p.1 := by omega
          exact (maximalIdeal A ^ (k + 1 - i)).mul_mem_right _ (Ideal.pow_le_pow_right hle ha1)
      · intro a b ha hb i hi
        rw [map_add]
        exact Ideal.add_mem _ (ha i hi) (hb i hi)
    · intro hf
      let poly : PowerSeries A :=
        ∑ i ∈ Finset.range (k + 1), PowerSeries.C (PowerSeries.coeff i f) * PowerSeries.X ^ i
      have hpoly_mem : poly ∈ maximalIdeal (PowerSeries A) ^ (k + 1) := by
        refine Ideal.sum_mem _ fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hci : PowerSeries.coeff i f ∈ maximalIdeal A ^ (k + 1 - i) := hf i hi
        have hC_mem : PowerSeries.C (PowerSeries.coeff i f) ∈
            maximalIdeal (PowerSeries A) ^ (k + 1 - i) := by
          have hle : (maximalIdeal A).map PowerSeries.C ≤ maximalIdeal (PowerSeries A) := by
            rw [Ideal.map_le_iff_le_comap]
            intro a ha
            rw [Ideal.mem_comap, powerSeries_mem_maximalIdeal_iff, PowerSeries.constantCoeff_C]
            exact ha
          have hpow_le : ((maximalIdeal A).map PowerSeries.C) ^ (k + 1 - i) ≤
              maximalIdeal (PowerSeries A) ^ (k + 1 - i) := ideal_pow_mono_left hle _
          rw [← Ideal.map_pow] at hpow_le
          exact hpow_le (Ideal.mem_map_of_mem PowerSeries.C hci)
        have hX_mem : (PowerSeries.X : PowerSeries A) ^ i ∈ maximalIdeal (PowerSeries A) ^ i :=
          Ideal.pow_mem_pow powerSeries_X_mem_maximalIdeal i
        have hmul := Ideal.mul_mem_mul hC_mem hX_mem
        rw [← pow_add, Nat.sub_add_cancel (by omega)] at hmul
        exact hmul
      have hrem_zero : ∀ i < k + 1, PowerSeries.coeff i (f - poly) = 0 := fun i hi => by
        rw [map_sub, map_sum]
        have hsum : ∑ j ∈ Finset.range (k + 1),
            PowerSeries.coeff i (PowerSeries.C (PowerSeries.coeff j f) * PowerSeries.X ^ j) =
            PowerSeries.coeff i f := by
          rw [Finset.sum_eq_single i]
          · rw [PowerSeries.coeff_C_mul_X_pow, if_pos rfl]
          · intro j _ hji
            rw [PowerSeries.coeff_C_mul_X_pow, if_neg (Ne.symm hji)]
          · intro hni
            exact absurd (Finset.mem_range.mpr hi) hni
        rw [hsum, sub_self]
      have hrem_mem : f - poly ∈ maximalIdeal (PowerSeries A) ^ (k + 1) := by
        have hspan := powerSeries_mem_span_X_pow_of_coeff_zero (k + 1) (f - poly) hrem_zero
        have hle : Ideal.span {(PowerSeries.X : PowerSeries A) ^ (k + 1)} ≤
            maximalIdeal (PowerSeries A) ^ (k + 1) := by
          rw [Ideal.span_singleton_le_iff_mem]
          exact Ideal.pow_mem_pow powerSeries_X_mem_maximalIdeal (k + 1)
        exact hle hspan
      have hf_eq : f = poly + (f - poly) := by ring
      rw [hf_eq]
      exact Ideal.add_mem _ hpoly_mem hrem_mem

lemma powerSeries_isAdicComplete_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] :
    IsAdicComplete (maximalIdeal (PowerSeries A)) (PowerSeries A) := by
  refine { haus' := ?_, prec' := ?_ }
  · intro f hf
    ext i
    refine IsHausdorff.haus' (I := maximalIdeal A) (M := A) (PowerSeries.coeff i f) fun r => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    have hfi := hf (i + r + 1)
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top] at hfi
    have hcoeff := (powerSeries_mem_maximalIdeal_pow_iff (i + r + 1) f).mp hfi i (by omega)
    have hle : r ≤ i + r + 1 - i := by omega
    exact Ideal.pow_le_pow_right hle hcoeff
  · intro seq hseq
    have hcauchy_coeff : ∀ (i : ℕ) {a b : ℕ}, a ≤ b →
        PowerSeries.coeff i (seq (a + i + 1)) ≡ PowerSeries.coeff i (seq (b + i + 1))
          [SMOD (maximalIdeal A ^ a • (⊤ : Submodule A A))] := by
      intro i a b hab
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← map_sub]
      have h1 := hseq (show a + i + 1 ≤ b + i + 1 by omega)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1
      have h2 := (powerSeries_mem_maximalIdeal_pow_iff (a + i + 1) _).mp h1 i (by omega)
      have hle : a ≤ a + i + 1 - i := by omega
      exact Ideal.pow_le_pow_right hle h2
    let limCoeff : ℕ → A := fun i =>
      (IsPrecomplete.prec' (I := maximalIdeal A) (M := A)
        (fun a => PowerSeries.coeff i (seq (a + i + 1))) (hcauchy_coeff i)).choose
    have hlimCoeff : ∀ i a, PowerSeries.coeff i (seq (a + i + 1)) - limCoeff i ∈ maximalIdeal A ^ a := fun i a => by
      have h := (IsPrecomplete.prec' (I := maximalIdeal A) (M := A)
        (fun a => PowerSeries.coeff i (seq (a + i + 1))) (hcauchy_coeff i)).choose_spec a
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
      exact h
    let L : PowerSeries A := PowerSeries.mk limCoeff
    refine ⟨L, fun k => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, powerSeries_mem_maximalIdeal_pow_iff]
    intro i hi
    rw [map_sub]
    have h1 : PowerSeries.coeff i (seq k) - PowerSeries.coeff i (seq (k + i + 1)) ∈ maximalIdeal A ^ (k - i) := by
      rw [← map_sub]
      have hk := hseq (show k ≤ k + i + 1 by omega)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hk
      exact (powerSeries_mem_maximalIdeal_pow_iff k _).mp hk i hi
    have h2 : PowerSeries.coeff i (seq (k + i + 1)) - PowerSeries.coeff i L ∈ maximalIdeal A ^ (k - i) := by
      simp only [L, PowerSeries.coeff_mk]
      exact Ideal.pow_le_pow_right (Nat.sub_le k i) (hlimCoeff i k)
    have hsplit : PowerSeries.coeff i (seq k) - PowerSeries.coeff i L =
        (PowerSeries.coeff i (seq k) - PowerSeries.coeff i (seq (k + i + 1))) +
        (PowerSeries.coeff i (seq (k + i + 1)) - PowerSeries.coeff i L) := by ring
    rw [hsplit]
    exact Ideal.add_mem _ h1 h2

lemma powerSeries_isRegularLocalRing_and_dim {A : Type*} [CommRing A] [IsRegularLocalRing A] :
    IsRegularLocalRing (PowerSeries A) ∧
      ringKrullDim (PowerSeries A) = ringKrullDim A + 1 := by
  have hdimA : ringKrullDim A = ((maximalIdeal A).spanFinrank : WithBot ℕ∞) :=
    ((isRegularLocalRing_iff A).mp ‹IsRegularLocalRing A›).symm
  have hspan_le : (maximalIdeal (PowerSeries A)).spanFinrank ≤ (maximalIdeal A).spanFinrank + 1 := by
    have h1 := PowerSeries.spanFinrank_le_spanFinrank_map_constantCoeff_add_one_of_X_mem
      (I := maximalIdeal (PowerSeries A)) powerSeries_X_mem_maximalIdeal
    rwa [powerSeries_map_constantCoeff_maximalIdeal] at h1
  have hdim_ge : ((maximalIdeal A).spanFinrank + 1 : ℕ) ≤ ringKrullDim (PowerSeries A) := by
    have h1 := ringKrullDim_succ_le_ringKrullDim_powerseries (R := A)
    rw [hdimA] at h1
    simpa [Nat.cast_add, Nat.cast_one] using h1
  have hspan_le_dim : ((maximalIdeal (PowerSeries A)).spanFinrank : WithBot ℕ∞) ≤
      ringKrullDim (PowerSeries A) :=
    (Nat.cast_le.mpr hspan_le).trans hdim_ge
  have hreg : IsRegularLocalRing (PowerSeries A) :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ hspan_le_dim
  refine ⟨hreg, ?_⟩
  have hdim_le : ringKrullDim (PowerSeries A) ≤ ((maximalIdeal A).spanFinrank + 1 : ℕ) :=
    (ringKrullDim_le_spanFinrank_maximalIdeal (PowerSeries A)).trans (Nat.cast_le.mpr hspan_le)
  have hdim_eq : ringKrullDim (PowerSeries A) = ((maximalIdeal A).spanFinrank + 1 : ℕ) :=
    le_antisymm hdim_le hdim_ge
  rw [hdim_eq, hdimA]
  push_cast
  rfl

end IteratedPowerSeries

end OMA.H3Proof

namespace CohenNormalization

open IsLocalRing

/-- Extend a prescribed nonzerodivisor to a system of parameters in a Noetherian local ring. -/
theorem exists_parameters {B : Type*} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {a : B} (ha : a ∈ maximalIdeal B) (haReg : a ∈ nonZeroDivisors B) {m : ℕ}
    (hdim : ringKrullDim B = ((m + 1 : ℕ) : WithBot ℕ∞)) :
    ∃ x : Fin m → B, (∀ i, x i ∈ maximalIdeal B) ∧
      (Ideal.span {a} ⊔ Ideal.span (Set.range x)).radical = maximalIdeal B := by
  classical
  let I := Ideal.span {a}
  let Q := B ⧸ I
  let q : B →+* Q := Ideal.Quotient.mk I
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hI : I ≤ maximalIdeal B := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)
  have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
    (maximalIdeal.isMaximal B).ne_top hI)
  have : IsLocalRing Q := IsLocalRing.of_surjective' q hq
  have : IsLocalHom q := IsLocalHom.of_surjective q hq
  obtain ⟨s, hs, hsCard⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal Q)
  have hdimQ : ringKrullDim Q = (s.card : WithBot ℕ∞) := by
    rw [← maximalIdeal_height_eq_ringKrullDim]
    exact congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) hsCard.symm
  have hadd : (s.card : WithBot ℕ∞) + 1 = ((m + 1 : ℕ) : WithBot ℕ∞) :=
    (congrArg (· + 1) hdimQ.symm).trans
      ((ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
        haReg ha).trans hdim)
  have hcard : s.card = m := by
    have h : s.card + 1 = m + 1 := by exact_mod_cast hadd
    exact Nat.add_right_cancel h
  have hrad : (Ideal.span (s : Set Q)).radical = maximalIdeal Q := by
    refine le_antisymm ((maximalIdeal.isMaximal Q).isPrime.radical_le_iff.mpr hs.le) ?_
    rw [Ideal.radical_eq_sInf]
    exact le_sInf fun P ⟨hP, hprime⟩ => hs.2 ⟨hprime, hP⟩ (le_maximalIdeal hprime.ne_top)
  let e : Fin m ≃ s := (Finset.equivFinOfCardEq hcard).symm
  choose x hx using fun i : Fin m => hq (e i : Q)
  have hrange : q '' Set.range x = (s : Set Q) := by
    ext z
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [hx]
      exact (e i).2
    · intro hz
      use x (e.symm ⟨z, hz⟩), ⟨_, rfl⟩
      simp [hx]
  have hcomap : (Ideal.span (s : Set Q)).comap q = I ⊔ Ideal.span (Set.range x) := by
    rw [← hrange, ← Ideal.map_span, Ideal.comap_map_of_surjective q hq,
      ← RingHom.ker_eq_comap_bot, sup_comm, Ideal.mk_ker]
  have hrad' : (I ⊔ Ideal.span (Set.range x)).radical = maximalIdeal B := by
    rw [← hcomap, ← Ideal.comap_radical, hrad, maximalIdeal_comap]
  refine ⟨x, ?_, hrad'⟩
  intro i
  rw [← maximalIdeal_comap q]
  change q (x i) ∈ maximalIdeal Q
  rw [hx]
  exact hs.le (Ideal.subset_span (e i).2)

end CohenNormalization

namespace CohenNormalization

open IsLocalRing

theorem mvPowerSeries_isAdicComplete_maximalIdeal {V : Type*} [CommRing V] [IsLocalRing V]
    [IsAdicComplete (maximalIdeal V) V] (m : ℕ) :
    IsAdicComplete (maximalIdeal (MvPowerSeries (Fin m) V)) (MvPowerSeries (Fin m) V) := by
  induction m with
  | zero =>
    let e := (MvPowerSeries.isEmptyEquiv (Fin 0) V).toRingEquiv
    apply (IsAdicComplete.congr_ringEquiv (maximalIdeal _) e).mp
    rw [map_ringEquiv_maximalIdeal]
    infer_instance
  | succ m ih =>
    let e := (MvPowerSeries.finSuccEquiv V m).toRingEquiv
    let := ih
    apply (IsAdicComplete.congr_ringEquiv (maximalIdeal _) e).mp
    rw [map_ringEquiv_maximalIdeal]
    exact OMA.H3Proof.powerSeries_isAdicComplete_maximalIdeal

theorem mvPowerSeries_isRegularLocalRing_and_dim {V : Type*} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] (m : ℕ) :
    IsRegularLocalRing (MvPowerSeries (Fin m) V) ∧
      ringKrullDim (MvPowerSeries (Fin m) V) = ((m + 1 : ℕ) : WithBot ℕ∞) := by
  induction m with
  | zero =>
    let e := (MvPowerSeries.isEmptyEquiv (Fin 0) V).toRingEquiv
    refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, ?_⟩
    rw [e.ringKrullDim, IsDiscreteValuationRing.ringKrullDim_eq_one]
    rfl
  | succ m ih =>
    let e := (MvPowerSeries.finSuccEquiv V m).toRingEquiv
    let := ih.1
    obtain ⟨hregular, hdim⟩ :=
      OMA.H3Proof.powerSeries_isRegularLocalRing_and_dim (A := MvPowerSeries (Fin m) V)
    let := hregular
    refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, ?_⟩
    rw [e.ringKrullDim, hdim, ih.2]
    norm_cast

theorem mvPowerSeries_maximalIdeal_eq_span {V : Type*} [CommRing V] [IsLocalRing V]
    (p m : ℕ) (hp : maximalIdeal V = Ideal.span {(p : V)}) :
    maximalIdeal (MvPowerSeries (Fin m) V) =
      Ideal.span {(p : MvPowerSeries (Fin m) V)} ⊔
        Ideal.span (Set.range (MvPowerSeries.X : Fin m → MvPowerSeries (Fin m) V)) := by
  induction m with
  | zero =>
    let e := (MvPowerSeries.isEmptyEquiv (Fin 0) V).toRingEquiv
    rw [← map_ringEquiv_maximalIdeal e.symm, hp, Ideal.map_span, Set.image_singleton]
    simp only [map_natCast, Set.range_eq_empty, Ideal.span_empty, sup_bot_eq]
  | succ m ih =>
    let e := (MvPowerSeries.finSuccEquiv V m).toRingEquiv
    have hmax : maximalIdeal (PowerSeries (MvPowerSeries (Fin m) V)) =
        Ideal.span {PowerSeries.X} ⊔
          (maximalIdeal (MvPowerSeries (Fin m) V)).map PowerSeries.C := by
      have h := PowerSeries.eq_span_insert_X_of_X_mem_of_span_eq
        (R := MvPowerSeries (Fin m) V)
        OMA.H3Proof.powerSeries_X_mem_maximalIdeal
        (S := (maximalIdeal (MvPowerSeries (Fin m) V) : Set _))
        (by rw [Ideal.span_eq, OMA.H3Proof.powerSeries_map_constantCoeff_maximalIdeal])
      rwa [Ideal.span_insert, ← Ideal.map_span, Ideal.span_eq] at h
    have hzero : e.symm PowerSeries.X = MvPowerSeries.X 0 :=
      e.symm_apply_eq.mpr (by simp [e])
    have hsucc (i : Fin m) :
        e.symm (PowerSeries.C (MvPowerSeries.X i)) = MvPowerSeries.X i.succ :=
      e.symm_apply_eq.mpr (by simp [e])
    rw [← map_ringEquiv_maximalIdeal e.symm, hmax, ih]
    simp only [Ideal.map_sup, Ideal.map_span, Set.image_singleton,
      map_natCast, hzero, ← Set.range_comp', hsucc]
    rw [Fin.range_fin_succ (MvPowerSeries.X : Fin (m + 1) → _), Ideal.span_insert]
    simp only [Fin.tail_def, sup_left_comm]

end CohenNormalization

namespace CohenNormalization

/-- Evaluation of multivariate power series at elements of an adically complete local ring's
maximal ideal, with coefficients sent along the given ring homomorphism. -/
theorem exists_seriesMap {V B : Type*} [CommRing V] [CommRing B] [IsLocalRing B]
    [IsAdicComplete (IsLocalRing.maximalIdeal B) B] (φ : V →+* B) {m : ℕ}
    (x : Fin m → B) (hx : ∀ i, x i ∈ IsLocalRing.maximalIdeal B) :
    ∃ f : MvPowerSeries (Fin m) V →+* B,
      (∀ a : V, f (MvPowerSeries.C a) = φ a) ∧ ∀ i, f (MvPowerSeries.X i) = x i := by
  let I := IsLocalRing.maximalIdeal B
  let J := MvPolynomial.idealOfVars (Fin m) V
  let e := MvPolynomial.eval₂Hom φ x
  have hJ : J.map e ≤ I := by
    apply Ideal.map_le_iff_le_comap.mpr
    change Ideal.span (Set.range MvPolynomial.X) ≤ I.comap e
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change e (MvPolynomial.X i) ∈ I
    simpa only [e, MvPolynomial.eval₂Hom_X'] using hx i
  have hpow (n : ℕ) : J ^ n ≤ (I ^ n).comap e := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono hJ n
  let q (n : ℕ) : MvPolynomial (Fin m) V ⧸ J ^ n →+* B ⧸ I ^ n :=
    Ideal.quotientMap (I ^ n) e (hpow n)
  let g (n : ℕ) : MvPowerSeries (Fin m) V →+* B ⧸ I ^ n :=
    (q n).comp (MvPowerSeries.truncTotalAlgHom (Fin m) V n).toRingHom
  have hg : ∀ {k n : ℕ} (hle : k ≤ n), (Ideal.Quotient.factorPow I hle).comp (g n) = g k := by
    intro k n hle
    apply RingHom.ext
    intro s
    change Ideal.Quotient.mk (I ^ k) (e (s.truncTotal n)) =
      Ideal.Quotient.mk (I ^ k) (e (s.truncTotal k))
    rw [Ideal.Quotient.eq, ← map_sub]
    exact hpow k (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars hle le_rfl s)
  let f := IsAdicComplete.liftRingHom I g hg
  have he : (fun p : MvPolynomial (Fin m) V => f (p : MvPowerSeries (Fin m) V)) = e := by
    apply IsHausdorff.funext' I
    intro n p
    rw [IsAdicComplete.mk_liftRingHom]
    have h := (MvPowerSeries.truncTotalAlgHom (Fin m) V n).commutes p
    have hp : (MvPowerSeries.truncTotalAlgHom (Fin m) V n) (p : MvPowerSeries (Fin m) V) =
        Ideal.Quotient.mk (J ^ n) p := by
      simpa [MvPowerSeries.algebraMap_apply', MvPowerSeries.map_id] using h
    change q n ((MvPowerSeries.truncTotalAlgHom (Fin m) V n) ↑p) = _
    rw [hp]
    rfl
  refine ⟨f, ?_, ?_⟩
  · intro a
    simpa [e] using congrFun he (MvPolynomial.C a)
  · intro i
    simpa [e] using congrFun he (MvPolynomial.X i)

end CohenNormalization

namespace CohenNormalization

open IsLocalRing Submodule
open scoped Pointwise nonZeroDivisors

private theorem mem_ideal_smul_top_pi {A : Type*} [CommRing A] {n : ℕ} (I : Ideal A)
    (v : Fin n → A) : v ∈ I • (⊤ : Submodule A (Fin n → A)) ↔ ∀ i, v i ∈ I := by
  classical
  constructor
  · intro hv i
    have h := Submodule.mem_map_of_mem
      (f := LinearMap.proj (R := A) (φ := fun _ : Fin n => A) i) hv
    rw [Submodule.map_smul''] at h
    have hA : v i ∈ I • (⊤ : Submodule A A) := (smul_mono le_rfl le_top) h
    simpa only [smul_eq_mul, Ideal.mul_top] using hA
  · intro hv
    have hsum : ∑ i : Fin n, Pi.single i (v i) = v := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← hsum]
    apply Submodule.sum_mem
    intro i _
    have heq : Pi.single i (v i) = v i • (Pi.single i (1 : A)) := by
      ext j
      by_cases hij : j = i <;> simp [hij]
    rw [heq]
    exact Submodule.smul_mem_smul (hv i) Submodule.mem_top

private theorem precomplete_fin {A : Type*} [CommRing A] (I : Ideal A)
    [IsPrecomplete I A] (n : ℕ) : IsPrecomplete I (Fin n → A) := by
  classical
  constructor
  intro a ha
  have hcoord (i : Fin n) : ∃ c : A, ∀ k : ℕ,
      a k i ≡ c [SMOD (I ^ k • (⊤ : Submodule A A))] := by
    apply IsPrecomplete.prec' (I := I) (fun k => a k i)
    intro k l hkl
    have h := (mem_ideal_smul_top_pi (I ^ k) (a k - a l)).mp (SModEq.sub_mem.mp (ha hkl)) i
    simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Pi.sub_apply] using h
  choose c hc using hcoord
  use c
  intro k
  apply SModEq.sub_mem.mpr
  apply (mem_ideal_smul_top_pi (I ^ k) (a k - c)).mpr
  intro i
  have h := SModEq.sub_mem.mp (hc i k)
  simpa only [smul_eq_mul, Ideal.mul_top, Pi.sub_apply] using h

/-- Finite generators of the quotient lift to generators via completeness on the source. -/
theorem finite_of_complete_mod {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal A) [IsPrecomplete I A] [IsHausdorff I B]
    (h : Module.Finite A (B ⧸ I.map (algebraMap A B))) : Module.Finite A B := by
  classical
  let J := I • (⊤ : Submodule A B)
  let K := (I.map (algebraMap A B)).restrictScalars A
  have : Module.Finite A (B ⧸ K) := h
  let e := Submodule.quotEquivOfEq K J (Ideal.smul_top_eq_map I).symm
  have : Module.Finite A (B ⧸ J) := Module.Finite.of_surjective e.toLinearMap e.surjective
  obtain ⟨n, y, hy⟩ := Module.Finite.exists_fin (R := A) (M := B ⧸ J)
  choose z hz using fun i : Fin n => Submodule.mkQ_surjective J (y i)
  let g : (Fin n → A) →ₗ[A] B := Fintype.linearCombination A z
  have heq : J.mkQ ∘ₗ g = Fintype.linearCombination A y := by
    ext a
    simp only [LinearMap.comp_apply, g, Fintype.linearCombination_apply, map_sum, map_smul, hz]
  have hsurjmod : Function.Surjective (J.mkQ ∘ₗ g) := by
    rw [heq]
    exact (span_range_eq_top_iff_surjective_fintypeLinearCombination _ _).mp hy
  have : IsPrecomplete I (Fin n → A) := precomplete_fin I n
  exact Module.Finite.of_surjective g (surjective_of_mkQ_comp_surjective hsurjmod)

/-- The quotient of a Noetherian local algebra by a maximal-ideal-primary ideal is
finite over any coefficient ring surjecting onto its residue field. -/
theorem finite_quotient_of_residue_surjective {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing B] [IsNoetherianRing B] [Algebra A B] (J : Ideal B)
    (hrad : J.radical = maximalIdeal B)
    (hres : Function.Surjective ((residue B).comp (algebraMap A B))) :
    Module.Finite A (B ⧸ J) := by
  let D := B ⧸ J
  let π : B →+* D := Ideal.Quotient.mk J
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hle : J ≤ maximalIdeal B := hrad ▸ Ideal.le_radical
  have hproper : J ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top hle
  have : Nontrivial D := Ideal.Quotient.nontrivial_iff.mpr hproper
  have : IsLocalRing D := IsLocalRing.of_surjective' π hπ
  have hmax : (maximalIdeal B).map π = maximalIdeal D := map_maximalIdeal_of_surjective π hπ
  have : IsArtinianRing D := by
    apply (isArtinianRing_iff_isNilpotent_maximalIdeal D).mpr
    obtain ⟨n, hn⟩ := J.exists_radical_pow_le_of_fg J.radical.fg_of_isNoetherianRing
    refine ⟨n, ?_⟩
    rw [← hmax, ← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker]
    rw [show RingHom.ker π = J from Ideal.mk_ker]
    simpa only [hrad] using hn
  have hmap : Function.Surjective (algebraMap A (D ⧸ Ring.jacobson D)) := by
    intro q
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨b, rfl⟩ := hπ d
    obtain ⟨a, ha⟩ := hres (residue B b)
    have hd : algebraMap A B a - b ∈ maximalIdeal B := by
      rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
      exact ha
    refine ⟨a, ?_⟩
    change Ideal.Quotient.mk (Ring.jacobson D) (π (algebraMap A B a)) =
      Ideal.Quotient.mk (Ring.jacobson D) (π b)
    rw [Ideal.Quotient.eq, ← map_sub, ringJacobson_eq_maximalIdeal, ← hmax]
    exact Ideal.mem_map_of_mem π hd
  have : Module.Finite A (D ⧸ Ring.jacobson D) :=
    Module.Finite.of_surjective (Algebra.linearMap A _) hmap
  exact IsSemiprimaryRing.finite_of_isNoetherian A D D

/-- A finite map from a finite-dimensional domain cannot preserve dimension if
its kernel contains a nonzero element. -/
theorem injective_of_finite_of_dim {A B : Type*} [CommRing A] [CommRing B] [IsDomain A]
    [Nontrivial B] (f : A →+* B) (hf : f.Finite) {d : ℕ}
    (hA : ringKrullDim A = (d : WithBot ℕ∞)) (hB : ringKrullDim B = (d : WithBot ℕ∞)) :
    Function.Injective f := by
  let _ : Algebra A B := f.toAlgebra
  have : Module.Finite A B := hf
  by_contra h
  obtain ⟨a, b, heq, hab⟩ := Function.not_injective_iff.mp h
  let x := a - b
  have hx : x ≠ 0 := sub_ne_zero.mpr hab
  have hfx : f x = 0 := by rw [show x = a - b from rfl, map_sub, heq, sub_self]
  have hdim : ringKrullDim B ≤ ringKrullDim (A ⧸ Ideal.span {x}) := by
    rw [ringKrullDim_quotient, ringKrullDim]
    refine Order.krullDim_le_of_strictMono
      (fun P : PrimeSpectrum B => (⟨⟨P.asIdeal.comap f, inferInstance⟩, ?_⟩ :
        PrimeSpectrum.zeroLocus (R := A) (Ideal.span {x}))) ?_
    · exact (Ideal.span_singleton_le_iff_mem _).mpr (by simp [Ideal.mem_comap, hfx])
    · intro P Q hPQ
      have : P.asIdeal.IsPrime := P.isPrime
      exact Ideal.IsIntegral.comap_lt_comap (show P.asIdeal < Q.asIdeal from hPQ)
  have hx' : x ∈ A⁰ := mem_nonZeroDivisors_of_ne_zero hx
  have hle := (add_le_add_left hdim (1 : WithBot ℕ∞)).trans
    (ringKrullDim_quotient_succ_le_of_nonZeroDivisor hx')
  rw [hA, hB] at hle
  exact (not_le_of_gt (by exact_mod_cast Nat.lt_succ_self d)) hle

end CohenNormalization

open IsLocalRing OMA.H3Proof CohenNormalization in
theorem OMA.solution : OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R1.H1 := by
  intro B _ _ _ _ _ p m hp _ hCharZero hCharP hdim
  have : CharZero B := hCharZero
  have : CharP (ResidueField B) p := hCharP
  have : Fact p.Prime := ⟨hp⟩
  have hp_mem : (p : B) ∈ maximalIdeal B := (residue_eq_zero_iff (p : B)).mp (by
    rw [map_natCast, CharP.cast_eq_zero (ResidueField B) p])
  have hp_reg : (p : B) ∈ nonZeroDivisors B :=
    mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero)
  obtain ⟨x, hx, hrad⟩ := exists_parameters hp_mem hp_reg hdim
  let k := ResidueField B
  obtain ⟨s, hind, hspan⟩ := exists_pBasis k p
  let V := CohenRing k p s
  have hDVR : IsDiscreteValuationRing V := CohenRing_isDVR k p s hind hspan
  have hcomp : IsAdicComplete (maximalIdeal V) V :=
    CohenRing_isAdicComplete k p s hind hspan
  have hmaxV : maximalIdeal V = Ideal.span {(p : V)} :=
    CohenRing_maximalIdeal_eq_span_p k p s hind hspan
  obtain ⟨φ, hφ⟩ := exists_cohenMapToR B p hp_mem s hind hspan
  have hzeroV : CharZero V := ⟨fun a b heq => by
    apply CharZero.cast_injective (R := B)
    simpa only [map_natCast] using congrArg φ heq⟩
  obtain ⟨f, hfC, hfX⟩ := exists_seriesMap φ x hx
  let A := MvPowerSeries (Fin m) V
  have : IsDomain A := NoZeroDivisors.to_isDomain A
  let _ : Algebra A B := f.toAlgebra
  let I : Ideal A := maximalIdeal A
  have hpres : I.map f = Ideal.span {(p : B)} ⊔ Ideal.span (Set.range x) := by
    change (maximalIdeal A).map f = _
    rw [mvPowerSeries_maximalIdeal_eq_span p m hmaxV, Ideal.map_sup]
    have hp_f : f (p : A) = (p : B) := map_natCast f p
    simp only [Ideal.map_span, Set.image_singleton, ← Set.range_comp', hp_f, hfX]
  have hrad' : (I.map (algebraMap A B)).radical = maximalIdeal B := by
    change (I.map f).radical = _
    rw [hpres, hrad]
  have hres : Function.Surjective ((residue B).comp (algebraMap A B)) := by
    intro y
    obtain ⟨a, ha⟩ := cohenToK_surjective k p s hind hspan y
    refine ⟨MvPowerSeries.C a, ?_⟩
    change residue B (f (MvPowerSeries.C a)) = y
    rw [hfC, hφ]
    exact ha
  have hfiniteMod := finite_quotient_of_residue_surjective (I.map (algebraMap A B)) hrad' hres
  have : IsAdicComplete I A := mvPowerSeries_isAdicComplete_maximalIdeal (V := V) m
  have : IsHausdorff I B := IsHausdorff.of_map (Ideal.le_radical.trans hrad'.le)
  have hfinite : f.Finite := finite_of_complete_mod I hfiniteMod
  have hdimA : ringKrullDim A = ((m + 1 : ℕ) : WithBot ℕ∞) :=
    (mvPowerSeries_isRegularLocalRing_and_dim (V := V) m).2
  have hinj : Function.Injective f := injective_of_finite_of_dim f hfinite hdimA hdim
  exact ⟨V, inferInstance, inferInstance, hDVR, hcomp, f, hzeroV, hmaxV, hinj, hfinite,
    fun i => hfX i ▸ hx i⟩
