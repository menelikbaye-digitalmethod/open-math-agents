import OMAStatements.S_mo_194400
/- References:
Manfred Göbel, Computing Bases for Rings of Permutation-invariant Polynomials, 1995, https://www.sciencedirect.com/science/article/pii/S0747717185710176
Maxim Stykow, Invariant Laurent polynomials under cyclic group action, 2015, https://mathoverflow.net/questions/194400
-/
-- Problem: mo-194400 (statement written in this run, statements/mo-194400.lean)
-- Credit: @julianibarz


open scoped BigOperators

namespace Mo194400Combinatorics

def indicator {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : ι) : ℤ :=
  if i ∈ s then 1 else 0

theorem sum_indicator {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) :
    (∑ i, indicator s i) = (s.card : ℤ) := by
  simp [indicator]

/-- Selecting the high coordinates is the unique way to maximize the square sum. -/
theorem gapWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℤ) (s t : Finset ι) (k : ℤ)
    (ht : ∀ i, i ∈ t ↔ k ≤ b i) (hc : s.card = t.card) (hne : s ≠ t) :
    (∑ i, (b i + indicator s i) ^ 2) < ∑ i, (b i + indicator t i) ^ 2 := by
  classical
  let w (u : Finset ι) (i : ι) :=
    (b i + indicator u i) ^ 2 - 2 * k * indicator u i
  have pointwise (i : ι) : w s i ≤ w t i := by
    by_cases hs : i ∈ s <;> by_cases hi : i ∈ t
    · simp [w, indicator, hs, hi]
    · have h := lt_of_not_ge (mt (ht i).mpr hi)
      simp only [w, indicator, hs, hi, if_true, if_false]
      nlinarith
    · have h := (ht i).mp hi
      simp only [w, indicator, hs, hi, if_true, if_false]
      nlinarith
    · simp [w, indicator, hs, hi]
  have diff : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
    by_contra! h
    exact hne (Finset.ext h)
  obtain ⟨i, hi⟩ := diff
  have strictly : w s i < w t i := by
    by_cases hs : i ∈ s <;> by_cases ht' : i ∈ t
    · exact (hi (iff_of_true hs ht')).elim
    · have h := lt_of_not_ge (mt (ht i).mpr ht')
      have h' : b i ≤ k - 1 := by omega
      simp only [w, indicator, hs, ht', if_true, if_false]
      nlinarith
    · have h := (ht i).mp ht'
      simp only [w, indicator, hs, ht', if_true, if_false]
      nlinarith
    · exact (hi (iff_of_false hs ht')).elim
  have hsum : (∑ i, w s i) < ∑ i, w t i :=
    Finset.sum_lt_sum (fun i _ => pointwise i) ⟨i, Finset.mem_univ i, strictly⟩
  simp only [w, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_indicator, hc] at hsum
  omega

end Mo194400Combinatorics

open scoped BigOperators

namespace Mo194400Combinatorics

theorem special_degree {n : ℕ} (a : Fin n → ℕ)
    (h : ∀ i m, m < a i → ∃ j, a j = m) :
    (∑ i, a i) ≤ n * (n - 1) / 2 := by
  classical
  let r (i j : Fin n) : ℕ := if a j < a i then 1 else 0
  have hrank (i : Fin n) : a i ≤ ∑ j, r i j := by
    let below := Finset.univ.filter (fun j : Fin n => a j < a i)
    let pick (m : ℕ) : Fin n :=
      if hm : m < a i then (h i m hm).choose else i
    have hp (m : ℕ) (hm : m ∈ Finset.range (a i)) : a (pick m) = m := by
      have hlt := Finset.mem_range.mp hm
      simpa only [pick, dif_pos hlt] using (h i m hlt).choose_spec
    have hmap : ∀ m ∈ Finset.range (a i), pick m ∈ below := by
      intro m hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp m hm).symm ▸ Finset.mem_range.mp hm⟩
    have hinj : Set.InjOn pick (Finset.range (a i) : Set ℕ) := by
      intro x hx y hy he
      exact (hp x hx).symm.trans ((congrArg a he).trans (hp y hy))
    have hh := Finset.card_le_card_of_injOn pick hmap hinj
    have hleft : (∑ _ ∈ Finset.range (a i), (1 : ℕ)) = a i := by simp
    simpa only [hleft, below, Finset.card_eq_sum_ones,
      Finset.sum_filter, r] using hh
  have hle (i : Fin n) : (∑ j, (r i j + r j i)) ≤ n - 1 := by
    have he : (∑ j, (if i = j then 0 else 1 : ℕ)) = n - 1 := by
      have hz := Finset.sum_erase_add Finset.univ
        (fun j : Fin n => if i = j then 0 else (1 : ℕ)) (Finset.mem_univ i)
      have hs : (∑ j ∈ (Finset.univ : Finset (Fin n)).erase i,
          (if i = j then 0 else 1 : ℕ)) = ∑ _j ∈ (Finset.univ : Finset (Fin n)).erase i, 1 := by
        apply Finset.sum_congr rfl
        intro j hj
        exact if_neg (Ne.symm (Finset.mem_erase.mp hj).1)
      rw [← hz, hs]
      simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
    rw [← he]
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i = j
    · subst j
      simp [r]
    · rcases lt_trichotomy (a i) (a j) with hlt | heq | hgt
      · simp [r, hij, hlt, not_lt_of_ge hlt.le]
      · simp [r, hij, heq]
      · simp [r, hij, hgt, not_lt_of_ge hgt.le]
  have htotal : (∑ i, ∑ j, (r i j + r j i)) ≤ n * (n - 1) := by
    simpa using Finset.sum_le_sum (fun (i : Fin n) (_ : i ∈ Finset.univ) => hle i)
  simp only [Finset.sum_add_distrib] at htotal
  rw [show (∑ i, ∑ j, r j i) = ∑ i, ∑ j, r i j from Finset.sum_comm] at htotal
  have hsum : (∑ i, a i) ≤ ∑ i, ∑ j, r i j := Finset.sum_le_sum (fun i _ => hrank i)
  omega

end Mo194400Combinatorics

open OMA.S_mo_194400
open scoped BigOperators

namespace Mo194400Combinatorics

theorem finiteGenSet (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p))) :
    (genSet p G).Finite := by
  classical
  let B := p * (p - 1) / 2
  let small : Finset (Fin p → ℕ) :=
    Finset.univ.image (fun a : Fin p → Fin (B + 1) => fun i => (a i).val)
  have hf : {x | ∃ a : Fin p → ℕ, (∑ i, a i) ≤ B ∧ x = orbSum p G a}.Finite := by
    apply ((small.image (orbSum p G)).finite_toSet).subset
    rintro x ⟨a, ha, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨a, Finset.mem_image.mpr ?_, rfl⟩
    refine ⟨fun i => ⟨a i, ?_⟩, Finset.mem_univ _, rfl⟩
    exact Nat.lt_succ_of_le ((Finset.single_le_sum
      (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)).trans ha)
  exact ((Set.finite_singleton _).union ((Set.finite_Icc 1 p).image _)).union hf

theorem rename_single {p : ℕ} (π : Equiv.Perm (Fin p)) (a : Fin p → ℤ) (c : ℤ) :
    laurentRename p π (AddMonoidAlgebra.single a c) =
      AddMonoidAlgebra.single (permAddEquiv p π a) c := by
  classical
  ext z
  simp only [laurentRename, AddMonoidAlgebra.coeff_domCongr,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have he : a = (permAddEquiv p π).symm z ↔ permAddEquiv p π a = z := by
    constructor
    · rintro rfl
      exact (permAddEquiv p π).apply_symm_apply z
    · intro h
      rw [← h, AddEquiv.symm_apply_apply]
  simp only [he]

theorem rename_mul {p : ℕ} (π ρ : Equiv.Perm (Fin p))
    (f : AddMonoidAlgebra ℤ (Fin p → ℤ)) :
    laurentRename p (π * ρ) f = laurentRename p π (laurentRename p ρ f) := by
  ext z
  simp only [laurentRename, AddMonoidAlgebra.coeff_domCongr]
  rfl

noncomputable def mono {p : ℕ} (a : Fin p → ℤ) : AddMonoidAlgebra ℤ (Fin p → ℤ) :=
  AddMonoidAlgebra.single a 1

theorem prod_variables {p : ℕ} (s : Finset (Fin p)) :
    (∏ i ∈ s, mono (Pi.single i (1 : ℤ))) = mono (fun i => if i ∈ s then 1 else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, ih]
    simp only [mono, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      simp [hi]
    · simp [h, Finset.mem_insert, Pi.add_apply]

theorem expand_esymm (p k : ℕ) :
    esymmLaurent p k = ∑ s ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
      mono (fun i => if i ∈ s then 1 else 0) := by
  classical
  simp only [esymmLaurent, MvPolynomial.esymm, map_sum, map_prod, polyToLaurent,
    MvPolynomial.aeval_X]
  exact Finset.sum_congr rfl (fun s _ => prod_variables s)

theorem inverse_esymm (p : ℕ) : sigmaInv p * esymmLaurent p p = 1 := by
  have hs : (Finset.univ : Finset (Fin p)).powersetCard p = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin p))
  rw [expand_esymm, hs, Finset.sum_singleton]
  simp only [sigmaInv, mono, Finset.mem_univ, if_true,
    AddMonoidAlgebra.single_mul_single, mul_one]
  rw [show ((fun _ : Fin p => (-1 : ℤ)) + fun _ => (1 : ℤ)) = 0 by
    funext i
    simp [Pi.add_apply]]
  rfl

theorem fixed_zpowers {p : ℕ} (π : Equiv.Perm (Fin p))
    (f : AddMonoidAlgebra ℤ (Fin p → ℤ)) :
    f ∈ invSubalgebra p (Subgroup.zpowers π) ↔ laurentRename p π f = f := by
  constructor
  · intro hf
    exact hf π ⟨1, zpow_one π⟩
  · intro hf
    let H : Subgroup (Equiv.Perm (Fin p)) :=
      { carrier := {ρ | laurentRename p ρ f = f}
        one_mem' := by
          have h := rename_mul (1 : Equiv.Perm (Fin p)) 1 f
          rw [one_mul] at h
          exact (laurentRename p 1).injective h.symm
        mul_mem' := by
          intro ρ τ hρ hτ
          change laurentRename p ρ f = f at hρ
          change laurentRename p τ f = f at hτ
          change laurentRename p (ρ * τ) f = f
          rw [rename_mul, hτ, hρ]
        inv_mem' := by
          intro ρ hρ
          change laurentRename p ρ f = f at hρ
          change laurentRename p ρ⁻¹ f = f
          have h := rename_mul ρ⁻¹ ρ f
          rw [inv_mul_cancel, hρ] at h
          exact h.symm.trans (by
            have h₁ := rename_mul (1 : Equiv.Perm (Fin p)) 1 f
            rw [one_mul] at h₁
            exact (laurentRename p 1).injective h₁.symm) }
    have hH : Subgroup.zpowers π ≤ H := (Subgroup.zpowers_le).mpr hf
    exact fun ρ hρ => hH hρ

end Mo194400Combinatorics

open OMA.S_mo_194400
open scoped BigOperators

namespace Mo194400Orbits

abbrev Laurent (p : ℕ) := AddMonoidAlgebra ℤ (Fin p → ℤ)

noncomputable def orbit {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p))) (a : Fin p → ℤ) :
    Finset (Fin p → ℤ) :=
  open Classical in
  (Finset.univ.filter (· ∈ G)).image (fun π => permAddEquiv p π a)

theorem mem_orbit {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p))) (a z : Fin p → ℤ) :
    z ∈ orbit G a ↔ ∃ π ∈ G, permAddEquiv p π a = z := by
  classical
  simp [orbit]

noncomputable def orbitPolynomial {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p)))
    (a : Fin p → ℤ) : Laurent p :=
  ∑ z ∈ orbit G a, AddMonoidAlgebra.single z 1

theorem coeff_sum {p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Laurent p) (z : Fin p → ℤ) :
    (∑ i ∈ s, f i).coeff z = ∑ i ∈ s, (f i).coeff z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

theorem coeff_orbit {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p))) (a z : Fin p → ℤ) :
    (orbitPolynomial G a).coeff z = (if z ∈ orbit G a then 1 else 0 : ℤ) := by
  classical
  rw [orbitPolynomial, coeff_sum]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hz : z ∈ orbit G a
  · rw [if_pos hz]
    rw [Finset.sum_eq_single z]
    · simp
    · intro b hb h
      simp [h]
    · exact fun h => (h hz).elim
  · rw [if_neg hz]
    apply Finset.sum_eq_zero
    intro b hb
    have h : b ≠ z := fun he => hz (he ▸ hb)
    simp [h]

theorem coeff_eq_of_mem_orbit {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p))) {f : Laurent p}
    (hf : f ∈ invSubalgebra p G) {a z : Fin p → ℤ} (hz : z ∈ orbit G a) :
    f.coeff z = f.coeff a := by
  obtain ⟨π, hπ, rfl⟩ := (mem_orbit G a z).mp hz
  have h := congrArg (fun g : Laurent p => g.coeff (permAddEquiv p π a)) (hf π hπ)
  simpa only [laurentRename, AddMonoidAlgebra.coeff_domCongr, AddEquiv.symm_apply_apply] using h.symm

theorem orbitPolynomial_invariant {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p))) (a : Fin p → ℤ) :
    orbitPolynomial G a ∈ invSubalgebra p G := by
  classical
  intro π hπ
  ext z
  simp only [laurentRename, AddMonoidAlgebra.coeff_domCongr, coeff_orbit]
  have hz : (permAddEquiv p π).symm z ∈ orbit G a ↔ z ∈ orbit G a := by
    simp only [mem_orbit]
    constructor
    · rintro ⟨ρ, hρ, he⟩
      refine ⟨π * ρ, G.mul_mem hπ hρ, ?_⟩
      rw [← (permAddEquiv p π).apply_symm_apply z, ← he]
      funext i
      change a ((π * ρ)⁻¹ i) = a (ρ⁻¹ (π⁻¹ i))
      rw [mul_inv_rev]
      rfl
    · rintro ⟨ρ, hρ, he⟩
      refine ⟨π⁻¹ * ρ, G.mul_mem (G.inv_mem hπ) hρ, ?_⟩
      rw [← he]
      funext i
      change a ((π⁻¹ * ρ)⁻¹ i) = a (ρ⁻¹ (π i))
      rw [mul_inv_rev, inv_inv]
      rfl
  by_cases h : z ∈ orbit G a
  · simp [h, hz.mpr h]
  · simp [h, mt hz.mp h]

theorem mem_of_orbits_mem {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p)))
    (A : Subalgebra ℤ (Laurent p)) (P : (Fin p → ℤ) → Prop)
    (hA : ∀ a, P a → orbitPolynomial G a ∈ A)
    (f : Laurent p) (hf : f ∈ invSubalgebra p G)
    (hsupp : ∀ a ∈ f.coeff.support, P a) : f ∈ A := by
  classical
  generalize hn : f.coeff.support.card = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hempty : f.coeff.support = ∅
    · have hz : f = 0 := by
        ext a
        have ha : a ∉ f.coeff.support := by simp [hempty]
        exact Finsupp.notMem_support_iff.mp ha
      simp [hz]
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      let g := f - f.coeff a • orbitPolynomial G a
      have hg : g ∈ invSubalgebra p G := (invSubalgebra p G).sub_mem hf
        ((invSubalgebra p G).smul_mem (orbitPolynomial_invariant G a) _)
      have hs : g.coeff.support ⊆ f.coeff.support.erase a := by
        intro z hz
        have hnz := Finsupp.mem_support_iff.mp hz
        simp only [g, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
          AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_orbit] at hnz
        have hno : z ∉ orbit G a := by
          intro ho
          exact hnz (by simp [ho, coeff_eq_of_mem_orbit G hf ho])
        have hne : z ≠ a := by
          rintro rfl
          exact hno ((mem_orbit G z z).mpr ⟨1, G.one_mem, by ext i; rfl⟩)
        exact Finset.mem_erase.mpr ⟨hne, Finsupp.mem_support_iff.mpr (by simpa [hno] using hnz)⟩
      have hlt : g.coeff.support.card < n := by
        rw [← hn]
        exact (Finset.card_le_card hs).trans_lt (Finset.card_lt_card (Finset.erase_ssubset ha))
      have hgm : g ∈ A := ih _ hlt g hg
        (fun z hz => hsupp z (Finset.mem_of_mem_erase (hs hz))) rfl
      have hterm := A.smul_mem (hA a (hsupp a ha)) (f.coeff a)
      simpa [g] using A.add_mem hgm hterm

end Mo194400Orbits

namespace Mo194400Reduction

open Mo194400Combinatorics Mo194400Orbits

noncomputable def upper {p : ℕ} (k : ℤ) (b : Fin p → ℤ) : Finset (Fin p) :=
  Finset.univ.filter (fun i => k ≤ b i)

theorem mem_upper {p : ℕ} (k : ℤ) (b : Fin p → ℤ) (i : Fin p) :
    i ∈ upper k b ↔ k ≤ b i := by simp [upper]

def raise {p : ℕ} (k : ℤ) (b : Fin p → ℤ) : Fin p → ℤ :=
  fun i => b i + if k ≤ b i then 1 else 0

def lower {p : ℕ} (k : ℤ) (a : Fin p → ℤ) : Fin p → ℤ :=
  fun i => a i - if k < a i then 1 else 0

theorem lower_raise {p : ℕ} (k : ℤ) (b : Fin p → ℤ) :
    lower k (raise k b) = b := by
  funext i
  by_cases h : k ≤ b i
  · have h' : k < b i + 1 := by omega
    simp [lower, raise, h, h']
  · have h' : ¬ k < b i := by omega
    simp [lower, raise, h, h']

theorem raise_lower {p : ℕ} (k : ℤ) (a : Fin p → ℤ) (h : ∀ i, a i ≠ k) :
    raise k (lower k a) = a := by
  funext i
  by_cases hi : k < a i
  · have hi' : k ≤ a i - 1 := by omega
    simp [lower, raise, hi, hi']
  · have hk := h i
    have hi' : ¬ k ≤ a i := by omega
    simp [lower, raise, hi, hi']

theorem upper_card_rename {p : ℕ} (k : ℤ) (b : Fin p → ℤ)
    (π : Equiv.Perm (Fin p)) :
    (upper k (permAddEquiv p π b)).card = (upper k b).card := by
  have h : (upper k b).map π.toEmbedding = upper k (permAddEquiv p π b) := by
    classical
    ext i
    simp only [Finset.mem_map, mem_upper, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨j, hj, rfl⟩
      simpa [permAddEquiv] using hj
    · intro hi
      exact ⟨π⁻¹ i, hi, by simp⟩
  rw [← h, Finset.card_map]

theorem weight_rename {p : ℕ} (π : Equiv.Perm (Fin p)) (b : Fin p → ℤ) :
    (∑ i, (permAddEquiv p π b i) ^ 2) = ∑ i, (b i) ^ 2 := by
  exact Equiv.sum_comp π.symm (fun i => (b i) ^ 2)

def weight {p : ℕ} (a : Fin p → ℤ) : ℕ := (∑ i, (a i)^2 : ℤ).toNat

theorem weight_cast {p : ℕ} (a : Fin p → ℤ) : (weight a : ℤ) = ∑ i, (a i)^2 := by
  exact Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (a i))

theorem shifted_weight {p : ℕ} (k : ℤ) (b : Fin p → ℤ) (s : Finset (Fin p))
    (hs : s.card = (upper k b).card) (hneq : s ≠ upper k b) :
    weight (fun i => b i + indicator s i) < weight (raise k b) := by
  have h := gapWeight b s (upper k b) k (mem_upper k b) hs hneq
  have he : (fun i => b i + indicator (upper k b) i) = raise k b := by
    funext i
    simp [indicator, raise, mem_upper]
  rw [← he]
  exact_mod_cast (show (weight (fun i => b i + indicator s i) : ℤ) <
      (weight (fun i => b i + indicator (upper k b) i) : ℤ) by
    simpa only [weight_cast] using h)

theorem raise_orbit_image {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p)))
    (k : ℤ) (b : Fin p → ℤ) :
    open Classical in (orbit G b).image (raise k) = orbit G (raise k b) := by
  classical
  ext z
  simp only [Finset.mem_image, mem_orbit]
  constructor
  · rintro ⟨x, ⟨π, hπ, rfl⟩, rfl⟩
    exact ⟨π, hπ, rfl⟩
  · rintro ⟨π, hπ, rfl⟩
    exact ⟨permAddEquiv p π b, ⟨π, hπ, rfl⟩, rfl⟩

theorem leading_sum {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p))) (k : ℤ) (b : Fin p → ℤ) :
    (∑ z ∈ orbit G b, mono (raise k z)) = orbitPolynomial G (raise k b) := by
  classical
  unfold orbitPolynomial
  rw [← raise_orbit_image G k b, Finset.sum_image]
  · rfl
  · intro x _ y _ he
    simpa only [lower_raise] using congrArg (lower k) he

noncomputable def remainder {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p))) (k : ℤ)
    (b : Fin p → ℤ) : Laurent p :=
  open Classical in
  ∑ z ∈ orbit G b,
    ∑ s ∈ ((Finset.univ : Finset (Fin p)).powersetCard (upper k b).card).erase (upper k z),
      mono (fun i => z i + indicator s i)

theorem gap_product {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p))) (k : ℤ) (b : Fin p → ℤ) :
    esymmLaurent p (upper k b).card * orbitPolynomial G b =
      remainder G k b + orbitPolynomial G (raise k b) := by
  classical
  rw [expand_esymm, remainder, ← leading_sum G k b, ← Finset.sum_add_distrib, orbitPolynomial,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨π, _, hπ⟩ := (mem_orbit G b z).mp hz
  have hc : (upper k z).card = (upper k b).card := hπ ▸ upper_card_rename k b π
  let S := (Finset.univ : Finset (Fin p)).powersetCard (upper k b).card
  have hm : upper k z ∈ S := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩
  have hterm : mono (raise k z) = mono (fun i => z i + indicator (upper k z) i) := by
    congr 1
    funext i
    simp [indicator, raise, mem_upper]
  rw [hterm, Finset.sum_erase_add S _ hm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  simp only [mono, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  funext i
  simp [indicator, Pi.add_apply, add_comm]

theorem remainder_supported {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p))) (k : ℤ)
    (b : Fin p → ℤ) (a : Fin p → ℤ)
    (ha : a ∈ (remainder G k b).coeff.support)
    (hb : ∀ i, 0 ≤ b i) :
    (∀ i, 0 ≤ a i) ∧ weight a < weight (raise k b) := by
  classical
  have hnonzero := Finsupp.mem_support_iff.mp ha
  simp only [remainder, coeff_sum, mono, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply] at hnonzero
  by_contra h
  apply hnonzero
  apply Finset.sum_eq_zero
  intro z hz
  apply Finset.sum_eq_zero
  intro s hs
  split_ifs with he
  · exfalso
    obtain ⟨π, _, rfl⟩ := (mem_orbit G b z).mp hz
    apply h
    refine ⟨?_, ?_⟩
    · intro i
      have hbi := hb (π⁻¹ i)
      rw [← he]
      change 0 ≤ b (π⁻¹ i) + indicator s i
      unfold indicator
      split <;> omega
    · rw [← he]
      have hcard := (Finset.mem_powersetCard.mp (Finset.mem_erase.mp hs).2).2
      rw [← upper_card_rename k b π] at hcard
      have hw := shifted_weight k (permAddEquiv p π b) s hcard (Finset.mem_erase.mp hs).1
      have heq : raise k (permAddEquiv p π b) = permAddEquiv p π (raise k b) := rfl
      simpa only [heq, weight, weight_rename] using hw
  · rfl

end Mo194400Reduction


namespace Mo194400Generation

open Mo194400Combinatorics Mo194400Orbits Mo194400Reduction

theorem orbSum_eq {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p))) (a : Fin p → ℕ) :
    orbSum p G a = orbitPolynomial G (fun i => (a i : ℤ)) := by
  classical
  let castVector (b : Fin p → ℕ) : Fin p → ℤ := fun i => b i
  let permute (π : Equiv.Perm (Fin p)) : Fin p → ℕ := fun i => a (π⁻¹ i)
  let perms := Finset.univ.filter (fun π : Equiv.Perm (Fin p) => π ∈ G)
  change (∑ b ∈ perms.image permute, AddMonoidAlgebra.single (castVector b) (1 : ℤ)) =
    ∑ z ∈ perms.image (castVector ∘ permute), AddMonoidAlgebra.single z (1 : ℤ)
  rw [← Finset.image_image]
  have hinj : Set.InjOn castVector (perms.image permute : Set (Fin p → ℕ)) := by
    intro x _ y _ h
    funext i
    have hi : (x i : ℤ) = (y i : ℤ) := congrFun h i
    exact_mod_cast hi
  symm
  apply Finset.sum_image
  exact hinj

theorem esymm_invariant (p k : ℕ) (G : Subgroup (Equiv.Perm (Fin p))) :
    esymmLaurent p k ∈ invSubalgebra p G := by
  classical
  intro π _
  rw [expand_esymm, map_sum]
  refine Finset.sum_bij (fun s _ => s.map π.toEmbedding) ?_ ?_ ?_ ?_
  · intro s hs
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by simpa using (Finset.mem_powersetCard.mp hs).2⟩
  · intro s hs t ht he
    exact Finset.map_injective _ he
  · intro s hs
    refine ⟨s.map π.symm.toEmbedding, ?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by simpa using (Finset.mem_powersetCard.mp hs).2⟩
    · ext i
      simp
  · intro s _
    simp only [mono, rename_single]
    congr 1
    funext i
    simp [permAddEquiv]

theorem sigmaInv_invariant (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p))) :
    sigmaInv p ∈ invSubalgebra p G := by
  intro π _
  rw [sigmaInv, rename_single]
  rfl

theorem adjoin_le_invariant (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p))) :
    Algebra.adjoin ℤ (genSet p G) ≤ invSubalgebra p G := by
  apply Algebra.adjoin_le
  intro x hx
  rcases hx with (h | ⟨k, _, rfl⟩) | ⟨a, _, rfl⟩
  · obtain rfl : x = sigmaInv p := h
    exact sigmaInv_invariant p G
  · exact esymm_invariant p k G
  · rw [orbSum_eq]
    exact orbitPolynomial_invariant _ _

theorem nonnegative_orbit_mem (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p)))
    (a : Fin p → ℤ) (ha : ∀ i, 0 ≤ a i) :
    orbitPolynomial G a ∈ Algebra.adjoin ℤ (genSet p G) := by
  classical
  let A := Algebra.adjoin ℤ (genSet p G)
  induction hn : weight a using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases hspecial : ∀ (i : Fin p) (m : ℕ), m < (a i).toNat → ∃ j, (a j).toNat = m
    · let an : Fin p → ℕ := fun i => (a i).toNat
      have hc : (fun i => (an i : ℤ)) = a := funext fun i => Int.toNat_of_nonneg (ha i)
      have hgen : orbSum p G an ∈ A := Algebra.subset_adjoin (Set.mem_union_right _
        ⟨an, special_degree an hspecial, rfl⟩)
      simpa only [orbSum_eq, hc] using hgen
    · push Not at hspecial
      obtain ⟨i, m, hm, hmissing⟩ := hspecial
      let k := (m : ℤ)
      have hii : k < a i := by
        have hi := Int.toNat_of_nonneg (ha i)
        omega
      have hk (j : Fin p) : a j ≠ k := by
        intro h
        apply hmissing j
        simp [k, h]
      let b := lower k a
      have hab : raise k b = a := raise_lower k a hk
      have hb (j : Fin p) : 0 ≤ b j := by
        have hnj := ha j
        have hk0 : 0 ≤ k := Int.natCast_nonneg _
        dsimp [b, lower]
        split <;> omega
      have hlt : weight b < weight a := by
        suffices (∑ j, (b j)^2) < ∑ j, (a j)^2 by
          exact_mod_cast (show (weight b : ℤ) < (weight a : ℤ) by simpa only [weight_cast])
        apply Finset.sum_lt_sum
        · intro j _
          have hnj := ha j
          have hbj := hb j
          have hj : b j ≤ a j := by
            dsimp [b, lower]
            split <;> omega
          exact pow_le_pow_left₀ hbj hj _
        · refine ⟨i, Finset.mem_univ _, ?_⟩
          have hbi := hb i
          have hi : b i = a i - 1 := by simp [b, lower, hii]
          rw [hi] at hbi ⊢
          nlinarith
      have hbm : orbitPolynomial G b ∈ A := ih _ (hn ▸ hlt) b hb rfl
      have hu : 1 ≤ (upper k b).card := by
        have hi : k ≤ b i := by
          have he : b i = a i - 1 := by simp [b, lower, hii]
          omega
        exact Finset.card_pos.mpr ⟨i, (mem_upper _ _ _).mpr hi⟩
      have hem : esymmLaurent p (upper k b).card ∈ A :=
        Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_right _
          ⟨_, ⟨hu, by simpa using (upper k b).card_le_univ⟩, rfl⟩))
      have hid := gap_product G k b
      rw [hab] at hid
      have hr : remainder G k b ∈ invSubalgebra p G := by
        have he : remainder G k b =
            esymmLaurent p (upper k b).card * orbitPolynomial G b - orbitPolynomial G a :=
          eq_sub_of_add_eq hid.symm
        rw [he]
        exact (invSubalgebra p G).sub_mem
          ((invSubalgebra p G).mul_mem (esymm_invariant _ _ _) (orbitPolynomial_invariant _ _))
          (orbitPolynomial_invariant _ _)
      have hrm : remainder G k b ∈ A :=
        mem_of_orbits_mem G A (fun z => (∀ j, 0 ≤ z j) ∧ weight z < n)
          (fun z hz => ih _ hz.2 z hz.1 rfl) _ hr (by
            intro z hz
            simpa [hab, hn] using remainder_supported G k b z hz hb)
      have he : orbitPolynomial G a =
          esymmLaurent p (upper k b).card * orbitPolynomial G b - remainder G k b :=
        eq_sub_of_add_eq ((add_comm _ _).trans hid.symm)
      rw [he]
      exact A.sub_mem (A.mul_mem hem hbm) hrm

theorem sigma_pow (p n : ℕ) : sigmaInv p ^ n = mono (fun _ : Fin p => -(n : ℤ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    simp only [sigmaInv, mono, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1
    funext i
    simp [Pi.add_apply, Nat.cast_succ]
    ring

theorem translate_orbit {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p)))
    (a : Fin p → ℤ) (n : ℕ) :
    sigmaInv p ^ n * orbitPolynomial G (fun i => a i + (n : ℤ)) = orbitPolynomial G a := by
  classical
  let f (z : Fin p → ℤ) : Fin p → ℤ := fun i => z i - (n : ℤ)
  have himage : (orbit G (fun i => a i + (n : ℤ))).image f = orbit G a := by
    ext z
    simp only [Finset.mem_image, mem_orbit]
    constructor
    · rintro ⟨y, ⟨π, hπ, rfl⟩, rfl⟩
      exact ⟨π, hπ, by funext i; simp [f, permAddEquiv]⟩
    · rintro ⟨π, hπ, rfl⟩
      exact ⟨_, ⟨π, hπ, rfl⟩, by funext i; simp [f, permAddEquiv]⟩
  unfold orbitPolynomial
  rw [sigma_pow, Finset.mul_sum, ← himage, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro z _
    simp only [mono, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1
    funext i
    simp [f, Pi.add_apply, sub_eq_add_neg, add_comm]
  · intro a _ b _ h
    funext i
    have hi := congrFun h i
    dsimp [f] at hi
    omega

theorem adjoin_eq_invariant (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p))) :
    Algebra.adjoin ℤ (genSet p G) = invSubalgebra p G := by
  classical
  apply le_antisymm (adjoin_le_invariant p G)
  intro f hf
  let A := Algebra.adjoin ℤ (genSet p G)
  apply mem_of_orbits_mem G A (fun _ => True) _ f hf (fun _ _ => trivial)
  intro a _
  let n : ℕ := ∑ i, (-a i).toNat
  have hneg (i : Fin p) : 0 ≤ a i + (n : ℤ) := by
    have hle : (-a i).toNat ≤ n :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (-a j).toNat) (Finset.mem_univ i)
    omega
  have hs : sigmaInv p ∈ A :=
    Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_singleton _)))
  rw [← translate_orbit G a n]
  exact A.mul_mem (A.pow_mem hs n) (nonnegative_orbit_mem p G _ hneg)

theorem all_groups (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p))) :
    (genSet p G).Finite ∧ Algebra.adjoin ℤ (genSet p G) = invSubalgebra p G ∧
      (invSubalgebra p G).FG := by
  classical
  have hf := finiteGenSet p G
  have he := adjoin_eq_invariant p G
  refine ⟨hf, he, ⟨hf.toFinset, ?_⟩⟩
  simpa only [Set.Finite.coe_toFinset] using he

end Mo194400Generation

open Mo194400Combinatorics Mo194400Generation

theorem OMA.solution : type_of% @OMA.S_mo_194400.main := by
  refine ⟨all_groups, ?_⟩
  intro p hp
  dsimp only
  obtain ⟨hf, he, hfg⟩ := all_groups p (Subgroup.zpowers (cyclicShift p hp))
  exact ⟨inverse_esymm p, hf, he, hfg, fixed_zpowers (cyclicShift p hp)⟩
