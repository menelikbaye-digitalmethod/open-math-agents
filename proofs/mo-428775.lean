import OMAStatements.S_mo_428775
import Mathlib

open Polynomial UniqueFactorizationMonoid Finset
namespace OMA.S_mo_428775

noncomputable section

local instance (F : Type) [Field F] : DecidableEq F := Classical.decEq F

private abbrev MD (F : Type) [Field F] (n : ℕ) := {p : F[X] // p.Monic ∧ p.natDegree = n}
private abbrev KD (F : Type) [Field F] (k n : ℕ) :=
  {p : F[X] // p.Monic ∧ p.natDegree = n ∧ KFree k p}

private noncomputable def mdEquiv (F : Type) [Field F] (n : ℕ) : (Fin n → F) ≃ MD F n := by
  classical
  let p (v : Fin n → F) : F[X] := X^n + ofFn n v
  have H (v) : (p v).Monic ∧ (p v).natDegree = n := by
    have h : (ofFn n v).degree < (X^n : F[X]).degree := by simpa using ofFn_degree_lt v
    exact ⟨monic_X_pow_add (ofFn_degree_lt v), by dsimp only [p]; rw [natDegree_add_eq_left_of_degree_lt h, natDegree_X_pow]⟩
  refine ⟨fun v => ⟨p v,H v⟩, fun f i => f.val.coeff i, ?_, ?_⟩
  · intro v
    funext i
    change (p v).coeff i = v i
    simp [p,coeff_X_pow, ofFn_coeff_eq_val_of_lt v i.isLt,ne_of_lt i.isLt]
  · intro f
    apply Subtype.ext
    ext i
    change (p (fun j => f.val.coeff j)).coeff i = _
    rcases lt_trichotomy i n with h|rfl|h
    · simp [p,coeff_X_pow,h, ne_of_lt h]
    · have H := f.property.1.coeff_natDegree
      rw [f.property.2] at H
      simp [p,coeff_X_pow,H]
    · have hh : f.val.natDegree < i := by rw [f.property.2]; exact h
      rw [coeff_eq_zero_of_natDegree_lt hh]
      simp [p,coeff_X_pow,ne_of_gt h,h.le]

private lemma mdCard (F : Type) [Field F] [Fintype F] (n : ℕ) : Nat.card (MD F n) = Fintype.card F ^ n := by
  rw [← Nat.card_congr (mdEquiv F n)]
  simp [Nat.card_pi, Nat.card_eq_fintype_card]

private lemma irrMem {F : Type} [Field F] {p a : F[X]} (h : a ∈ normalizedFactors p) :
    a.Monic ∧ Irreducible a := by
  classical
  have hp : p ≠ 0 := by rintro rfl; simpa using h
  obtain ⟨hi,hm,_⟩ := (Polynomial.mem_normalizedFactors_iff hp).mp h
  exact ⟨hm,hi⟩

private lemma refactor {F : Type} [Field F] {s : Multiset F[X]}
    (h : ∀ a ∈ s, a.Monic ∧ Irreducible a) : s.prod.Monic ∧ normalizedFactors s.prod = s := by
  constructor
  · induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.prod_cons]
      exact (h a (Multiset.mem_cons_self _ _)).1.mul (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))
  · rw [normalizedFactors_prod_eq s fun a ha => (h a ha).2]
    simpa using (Multiset.map_congr (g := id) rfl fun a ha => (h a ha).1.normalize_eq_self)

private lemma factor_eq {F : Type} [Field F] {p : F[X]} (hp : p.Monic) :
    (normalizedFactors p).prod = p := by
  classical
  simpa [hp.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors p

private lemma free_iff {F : Type} [Field F] {k : ℕ} (hk : 0 < k) {p : F[X]} (hp : p.Monic) :
    KFree k p ↔ ∀ a : F[X], (normalizedFactors p).count a < k := by
  classical
  constructor
  · intro h a
    by_cases H : a ∈ normalizedFactors p
    · obtain ⟨hm,hi⟩ := irrMem H
      by_contra! J
      apply h a hi
      rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hi.ne_zero) hp.ne_zero,
        hi.normalizedFactors_pow,hm.normalize_eq_self,← Multiset.le_count_iff_replicate_le]
      exact J
    · simpa [Multiset.count_eq_zero_of_notMem H] using hk
  · intro h a hi H
    rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hi.ne_zero) hp.ne_zero,
      hi.normalizedFactors_pow,← Multiset.le_count_iff_replicate_le] at H
    exact (not_le_of_gt (h _)) H

private lemma countSum {α : Type} [DecidableEq α] {ι : Type} (s : Finset ι)
    (f : ι → Multiset α) (a : α) : (∑ i ∈ s, f i).count a = ∑ i ∈ s, (f i).count a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [sum_insert hi,Multiset.count_add,ih]

private noncomputable def recount {α : Type} [DecidableEq α] (s : Multiset α)
    (f : ℕ → ℕ) : Multiset α := ∑ a ∈ s.toFinset, Multiset.replicate (f (s.count a)) a

private lemma recount_count {α : Type} [DecidableEq α] (s : Multiset α)
    (f : ℕ → ℕ) (hf : f 0 = 0) (a : α) : (recount s f).count a = f (s.count a) := by
  classical
  rw [recount,countSum]
  by_cases h : a ∈ s
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ he
      simp [Multiset.count_replicate,he]
    · intro hh
      exact (hh (Multiset.mem_toFinset.mpr h)).elim
  · have e : s.count a = 0 := Multiset.count_eq_zero_of_notMem h
    rw [e,hf]
    apply sum_eq_zero
    intro b hb
    have H : b ≠ a := fun he => h (he ▸ Multiset.mem_toFinset.mp hb)
    simp [Multiset.count_replicate,H]

private lemma countMul {α : Type} [DecidableEq α] (s : Multiset α) (a : α) (k : ℕ) :
    (k • s).count a = k * s.count a := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul,Multiset.count_add,ih,Nat.succ_mul]

private lemma decomposition {F : Type} [Field F] (k : ℕ) (hk : 0 < k) {p : F[X]}
    (hp : p.Monic) : ∃ a b : F[X], a.Monic ∧ b.Monic ∧ KFree k a ∧ a*b^k = p := by
  classical
  let s := normalizedFactors p
  let t := recount s (· % k)
  let u := recount s (· / k)
  have ht (a) : t.count a = s.count a % k := recount_count s (fun z => z % k) (Nat.zero_mod k) a
  have hu (a) : u.count a = s.count a / k := recount_count s (fun z => z / k) (Nat.zero_div k) a
  have ht' : t ≤ s := Multiset.le_iff_count.mpr fun a => ht a ▸ Nat.mod_le _ _
  have hu' : u ≤ s := Multiset.le_iff_count.mpr fun a => hu a ▸ Nat.div_le_self _ _
  obtain ⟨Mt,Ft⟩ := refactor fun a h => irrMem (Multiset.mem_of_le ht' h)
  obtain ⟨Mu,Fu⟩ := refactor fun a h => irrMem (Multiset.mem_of_le hu' h)
  refine ⟨t.prod,u.prod,Mt,Mu,(free_iff hk Mt).mpr ?_,?_⟩
  · intro a
    rw [Ft,ht]
    exact Nat.mod_lt _ hk
  · have E : normalizedFactors (t.prod*u.prod^k) = normalizedFactors p := by
      rw [normalizedFactors_mul Mt.ne_zero (pow_ne_zero _ Mu.ne_zero),normalizedFactors_pow,Ft,Fu]
      apply Multiset.ext.mpr
      intro a
      rw [Multiset.count_add,countMul,ht,hu]
      exact Nat.mod_add_div _ _
    rw [← factor_eq (Mt.mul (Mu.pow k)),E,factor_eq hp]

private lemma decompUnique {F : Type} [Field F] (k : ℕ) (hk : 0 < k) {a b c d : F[X]}
    (ha : a.Monic) (hb : b.Monic) (hc : c.Monic) (hd : d.Monic)
    (fa : KFree k a) (fc : KFree k c) (e : a*b^k = c*d^k) : a = c ∧ b = d := by
  classical
  have E := congrArg normalizedFactors e
  rw [normalizedFactors_mul ha.ne_zero (pow_ne_zero _ hb.ne_zero),
      normalizedFactors_mul hc.ne_zero (pow_ne_zero _ hd.ne_zero),normalizedFactors_pow,normalizedFactors_pow] at E
  have E' (x : F[X]) := congrArg (Multiset.count x) E
  simp only [Multiset.count_add,countMul] at E'
  have HA := (free_iff hk ha).mp fa
  have HC := (free_iff hk hc).mp fc
  have H (x : F[X]) : (normalizedFactors a).count x = (normalizedFactors c).count x ∧
      (normalizedFactors b).count x = (normalizedFactors d).count x := by
    have l := HA x
    have r := HC x
    have J := E' x
    constructor
    · have C := congrArg (· % k) J
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l, Nat.mod_eq_of_lt r] at C
      exact C
    · by_contra h
      rcases lt_or_gt_of_ne h with h|h
      · have h' := Nat.mul_le_mul_left k (Nat.succ_le_of_lt h)
        rw [Nat.mul_succ] at h'
        omega
      · have h' := Nat.mul_le_mul_left k (Nat.succ_le_of_lt h)
        rw [Nat.mul_succ] at h'
        omega
  have Xa := Multiset.ext.mpr fun x => (H x).1
  have Xb := Multiset.ext.mpr fun x => (H x).2
  exact ⟨by rw [← factor_eq ha,Xa,factor_eq hc],by rw [← factor_eq hb,Xb,factor_eq hd]⟩

private lemma splitCard (F : Type) [Field F] [Fintype F] (k n : ℕ) (hk : 0 < k) :
    Fintype.card F^n = ∑ i : Fin (n/k+1), Nat.card (KD F k (n-k*i.val)) * Fintype.card F^i.val := by
  classical
  letI (j : ℕ) : Finite (MD F j) := Finite.of_equiv _ (mdEquiv F j)
  letI (j : ℕ) : Finite (KD F k j) := Finite.of_injective
    (fun a : KD F k j => (⟨a.val,a.property.1,a.property.2.1⟩ : MD F j))
    (fun _ _ h => Subtype.ext (congrArg (fun z : MD F j => z.val) h))
  let f : (Σ i : Fin (n/k+1), KD F k (n-k*i.val) × MD F i.val) → MD F n := fun z =>
    ⟨z.2.1.val*z.2.2.val^k,z.2.1.property.1.mul (z.2.2.property.1.pow _),by
      rw [natDegree_mul z.2.1.property.1.ne_zero (pow_ne_zero _ z.2.2.property.1.ne_zero),
        natDegree_pow,z.2.1.property.2.1,z.2.2.property.2]
      have L := (Nat.le_div_iff_mul_le hk).mp (Nat.le_of_lt_succ z.1.isLt)
      rw [mul_comm] at L
      omega⟩
  have fi : Function.Injective f := by
    rintro ⟨i,a,b⟩ ⟨j,c,d⟩ H
    have E : a.val*b.val^k = c.val*d.val^k := congrArg Subtype.val H
    obtain ⟨A,B⟩ := decompUnique k hk a.property.1 b.property.1 c.property.1 d.property.1
      a.property.2.2 c.property.2.2 E
    have I : i = j := Fin.ext (by rw [← b.property.2,← d.property.2,B])
    subst j
    have A' : a = c := Subtype.ext A
    have B' : b = d := Subtype.ext B
    subst c
    subst d
    rfl
  have fs : Function.Surjective f := by
    intro p
    obtain ⟨a,b,ha,hb,hf,H⟩ := decomposition k hk p.property.1
    have E := congrArg natDegree H
    rw [natDegree_mul ha.ne_zero (pow_ne_zero _ hb.ne_zero), natDegree_pow,p.property.2] at E
    have he : b.natDegree ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; omega)
    refine ⟨⟨⟨b.natDegree,Nat.lt_succ_of_le he⟩, ⟨a,ha,?_,hf⟩,⟨b,hb,rfl⟩⟩,Subtype.ext H⟩
    change a.natDegree = n-k*b.natDegree
    omega
  rw [← mdCard F n, ← Nat.card_congr (Equiv.ofBijective f ⟨fi,fs⟩),Nat.card_sigma]
  simp_rw [Nat.card_prod,mdCard]

end

end OMA.S_mo_428775

open OMA.S_mo_428775

theorem OMA.solution : type_of% @OMA.S_mo_428775.main := by
  classical
  intro F _ _ k n hk
  have kp : 0 < k := by omega
  have H := splitCard F k n kp
  change Nat.card (KD F k n) = _
  by_cases L : n < k
  · rw [if_pos L]
    have E : n/k = 0 := Nat.div_eq_of_lt L
    generalize e : n/k = j at H
    rw [E] at e
    subst j
    simpa using H.symm
  · rw [if_neg L]
    have H' := splitCard F k (n-k) kp
    have T : n/k = (n-k)/k+1 := by
      have E : n-k+k = n := Nat.sub_add_cancel (by omega)
      have E' : (n-k+k)/k = (n-k)/k+1 := by rw [Nat.add_div_right _ kp]
      rwa [E] at E'
    rw [Fin.sum_univ_succ] at H
    simp only [Fin.val_zero,Nat.mul_zero,Nat.sub_zero,pow_zero,mul_one] at H
    have tail_eq : (∑ i : Fin (n/k), Nat.card (KD F k (n-k*i.succ.val)) *
        Fintype.card F^i.succ.val) =
        ∑ i : Fin ((n-k)/k+1), Nat.card (KD F k (n-k*i.succ.val)) *
        Fintype.card F^i.succ.val := by
      apply Fintype.sum_equiv (finCongr T)
      intro i
      rfl
    rw [tail_eq] at H
    have N (i : ℕ) : n-k*(i+1) = n-k-k*i := by rw [Nat.mul_succ,Nat.add_comm,Nat.sub_sub]
    simp only [Fin.val_succ,N,pow_succ,← mul_assoc,← Finset.sum_mul] at H
    rw [← H'] at H
    rw [← pow_succ] at H
    omega
