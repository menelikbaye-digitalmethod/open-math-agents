import OMAStatements.S_mo_488676

open Finset

/-!
If all sufficiently large integers have two distinct subset representations, two members a and b
must have the same 2-adic valuation. We remove a. Double counting finite subset sums by residue
shows that, for each odd prime q, infinitely many members of A are nonmultiples of q. Consequently
the residues modulo 2a obtainable as sums of arbitrarily large unused elements form a subgroup
of 2-power index. Modulo that subgroup a and b agree and have order at most two. Any representation
using a can therefore be modified by toggling b, then corrected by an unused tail sum. Every
residue modulo 2a is represented arbitrarily far out after removing a. The representation counts
after removal satisfy f(n)+f(n+a)=2 eventually, so positivity in every residue forces f=1 eventually.
-/

namespace OMA.MO488676
open OMA.S_mo_488676
noncomputable section
open scoped Classical
def witnesses (A : Set ℕ) (n : ℕ) : Finset (Finset ℕ) :=
  (((Finset.range (n+1)).filter (· ∈ A)).powerset).filter (fun T => ∑ x ∈ T, x = n)
@[simp] theorem mem_witnesses {A : Set ℕ} {n : ℕ} {T : Finset ℕ} :
    T ∈ witnesses A n ↔ (↑T : Set ℕ) ⊆ A ∧ ∑ x ∈ T, x = n := by
  simp only [witnesses, Finset.mem_filter, Finset.mem_powerset, and_congr_left_iff]
  intro hn
  constructor
  · intro h x hx
    exact (Finset.mem_filter.mp (h hx)).2
  · intro h x hx
    have hl : x ≤ ∑ z ∈ T, z := Finset.single_le_sum (fun i _ => Nat.zero_le i) hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h hx⟩

theorem R_eq (A : Set ℕ) (n : ℕ) (hn : 0 < n) : R A n = (witnesses A n).card := by
  rw [R, ← Set.ncard_coe_finset]
  congr 1
  ext T
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_witnesses]
  constructor
  · rintro ⟨h,_,hs⟩
    exact ⟨h,hs⟩
  · rintro ⟨h,hs⟩
    refine ⟨h,?_,hs⟩
    by_contra! hempty
    simp_all

theorem remove_rec {A : Set ℕ} {a : ℕ} (ha : a ∈ A) (n : ℕ) :
    (witnesses A (n + a)).card =
      (witnesses (A \ {a}) (n+a)).card + (witnesses (A \ {a}) n).card := by
  let W := witnesses A (n+a)
  let B := A \ {a}
  have hp : W.filter (a ∈ ·) = (witnesses B n).image (insert a) := by
    ext T
    constructor
    · intro ht
      obtain ⟨ht, hat⟩ := Finset.mem_filter.mp ht
      obtain ⟨hsub,hsum⟩ := mem_witnesses.mp ht
      apply Finset.mem_image.mpr
      refine ⟨T.erase a, mem_witnesses.mpr ⟨?_,?_⟩, Finset.insert_erase hat⟩
      · intro i hi
        exact ⟨hsub (Finset.mem_erase.mp hi).2, (Finset.mem_erase.mp hi).1⟩
      · have := Finset.sum_erase_add T (fun x => x) hat
        omega
    · intro ht
      obtain ⟨U, hu, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hs,he⟩ := mem_witnesses.mp hu
      have haU : a ∉ U := fun h => (hs h).2 rfl
      refine Finset.mem_filter.mpr ⟨mem_witnesses.mpr ⟨?_,?_⟩, Finset.mem_insert_self ..⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl|h
        · exact ha
        · exact (hs h).1
      · simp [Finset.sum_insert haU, he, Nat.add_comm]
  have hn : W.filter (a ∉ ·) = witnesses B (n+a) := by
    ext T
    simp only [Finset.mem_filter, W, mem_witnesses]
    constructor
    · rintro ⟨⟨hs,he⟩, hn⟩
      exact ⟨fun i hi => ⟨hs hi, fun (h : i = a) => hn (h ▸ hi)⟩, he⟩
    · rintro ⟨hs,he⟩
      exact ⟨⟨fun _ hi => (hs hi).1, he⟩, fun h => (hs h).2 rfl⟩
  have hinj : Set.InjOn (fun T : Finset ℕ => insert a T) (witnesses B n : Set (Finset ℕ)) := by
    intro T hT U hU he
    have ht : a ∉ T := fun h => ((mem_witnesses.mp hT).1 h).2 rfl
    have hu : a ∉ U := fun h => ((mem_witnesses.mp hU).1 h).2 rfl
    simpa [Finset.erase_insert ht, Finset.erase_insert hu] using congrArg (Finset.erase · a) he
  have hcard := Finset.card_filter_add_card_filter_not (s := W) (p := fun T => a ∈ T)
  rw [hp, hn, Finset.card_image_of_injOn hinj] at hcard
  exact hcard.symm.trans (Nat.add_comm ..)

open Filter


private def bigSums (B : Set ℕ) (m : ℕ) : Set (ZMod m) :=
  {r | ∀ z : ℕ, ∃ T : Finset ℕ, (∀ x ∈ T, x ∈ B ∧ z ≤ x) ∧ (∑ x ∈ T, (x : ZMod m)) = r}

private def tailMon (B : Set ℕ) (m : ℕ) : AddSubmonoid (ZMod m) where
  carrier := bigSums B m
  zero_mem' := fun _ => ⟨∅, by simp, by simp⟩
  add_mem' := by
    intro r s hr hs z
    obtain ⟨T,hT,hTr⟩ := hr z
    obtain ⟨U,hU,hUs⟩ := hs (max z (T.sup id + 1))
    have hd : Disjoint T U := by
      apply Finset.disjoint_left.mpr
      intro x hx hu
      have hlt := (hU x hu).2
      have hle : x ≤ T.sup id := Finset.le_sup (f := id) hx
      omega
    refine ⟨T ∪ U, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with ht | hu
      · exact hT x ht
      · exact ⟨(hU x hu).1, (le_max_left ..).trans (hU x hu).2⟩
    · rw [Finset.sum_union hd, hTr, hUs]

private def tailGroup (B : Set ℕ) (m : ℕ) [NeZero m] : AddSubgroup (ZMod m) where
  __ := tailMon B m
  neg_mem' := by
    intro r hr
    have h := (tailMon B m).nsmul_mem hr (m-1)
    suffices (m-1) • r = -r by rwa [this] at h
    apply eq_neg_iff_add_eq_zero.mpr
    rw [← succ_nsmul, Nat.sub_one_add_one (NeZero.ne m)]; simp [nsmul_eq_mul]

private theorem eventually_tail_mem (B : Set ℕ) (m : ℕ) [NeZero m] :
    ∀ᶠ x : ℕ in atTop, x ∈ B → (x : ZMod m) ∈ tailGroup B m := by
  classical
  have hr (r : ZMod m) : ∀ᶠ x : ℕ in atTop, x ∈ B → (x : ZMod m) = r → r ∈ tailGroup B m := by
    by_cases h : r ∈ tailGroup B m
    · exact Eventually.of_forall fun _ _ _ => h
    · change ¬ (∀ z : ℕ, ∃ T : Finset ℕ, (∀ x ∈ T, x ∈ B ∧ z ≤ x) ∧ ∑ x ∈ T, (x : ZMod m) = r) at h
      push Not at h
      obtain ⟨z,hz⟩ := h
      filter_upwards [eventually_ge_atTop z] with x hx hB he
      exfalso
      simpa [he] using hz {x} (by simp [hB, hx])
  filter_upwards [eventually_all.mpr hr] with x hx hB
  exact hx _ hB rfl

private theorem tail_quotient (B : Set ℕ) (m : ℕ) [NeZero m]
    (hod : ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ N, ∃ x ≥ N, x ∈ B ∧ ¬q ∣ x) :
    ∃ t, 2 ^ t ∣ m ∧ ∀ n : ℕ, (n : ZMod m) ∈ tailGroup B m ↔ 2 ^ t ∣ n := by
  let H := tailGroup B m
  let u : ZMod m ⧸ H := QuotientAddGroup.mk (1 : ZMod m)
  let d := addOrderOf u
  have hd (x : ℕ) : (x : ZMod m) ∈ H ↔ d ∣ x := by
    rw [show d ∣ x ↔ x • u = 0 from addOrderOf_dvd_iff_nsmul_eq_zero]
    rw [← QuotientAddGroup.eq_zero_iff]
    change QuotientAddGroup.mk (x : ZMod m) = 0 ↔ x • QuotientAddGroup.mk (1 : ZMod m) = (0 : ZMod m ⧸ H)
    simp [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  have hdm : d ∣ m := (hd m).mp (by simp [H])
  have hd0 : d ≠ 0 := fun h => (NeZero.ne m) (zero_dvd_iff.mp (h ▸ hdm))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_tail_mem B m)
  have ht := Nat.eq_prime_pow_of_unique_prime_dvd (p := 2) hd0 (by
    intro p hp hp'
    by_contra h
    obtain ⟨x,hx,hB,hq⟩ := hod p hp h N
    exact hq (hp'.trans ((hd x).mp (hN x hx hB))))
  exact ⟨d.primeFactorsList.length, ht ▸ hdm, fun n => ht ▸ hd n⟩

private theorem repeated (A : Set ℕ) (hpos : ∀ x ∈ A, 0 < x)
    (M : ℕ) (hM : 0 < M) (hm : R A M = 2) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a.factorization 2 = b.factorization 2 := by
  classical
  by_contra! hu
  have har : 1 < (witnesses A M).card := by rw [← R_eq _ _ hM, hm]; decide
  obtain ⟨T,U,hT,hU,hTU⟩ := Finset.one_lt_card_iff.mp har
  obtain ⟨hsT,hvT⟩ := mem_witnesses.mp hT
  obtain ⟨hsU,hvU⟩ := mem_witnesses.mp hU
  let P := T \ U
  let Q := U \ T
  have hpq : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro x hx hq
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hq).1
  have hpqsum : ∑ x ∈ P, x = ∑ x ∈ Q, x := by
    exact Finset.sum_sdiff_eq_sum_sdiff_iff.mpr (hvT.trans hvU.symm)
  have hnon : (P ∪ Q).Nonempty := by
    by_contra! he
    apply hTU
    ext x
    have hh : x ∉ P ∪ Q := by simp [he]
    simp only [P,Q,Finset.mem_union,Finset.mem_sdiff,not_or] at hh
    tauto
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image (P ∪ Q) (fun x => x.factorization 2) hnon
  have hSA : ∀ x ∈ P ∪ Q, x ∈ A := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact hsT (Finset.mem_sdiff.mp h).1
    · exact hsU (Finset.mem_sdiff.mp h).1
  let d := 2^(a.factorization 2 + 1)
  have hd (y : ℕ) (hy : y ∈ P ∪ Q) (hne : y ≠ a) : d ∣ y := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (hpos _ (hSA _ hy)).ne').mpr
    exact Nat.succ_le_of_lt (lt_of_le_of_ne (hmin _ hy) (hu _ (hSA _ ha) _ (hSA _ hy) hne.symm))
  apply Nat.pow_succ_factorization_not_dvd (hpos _ (hSA _ ha)).ne' Nat.prime_two
  have eliminate (V W : Finset ℕ) (hv : a ∈ V) (hw : a ∉ W)
      (vsub : V ⊆ P ∪ Q) (wsub : W ⊆ P ∪ Q) (he : ∑ x ∈ V, x = ∑ x ∈ W, x) : d ∣ a := by
    have dv : d ∣ ∑ x ∈ V.erase a, x :=
      Finset.dvd_sum fun y hy => hd _ (vsub (Finset.mem_erase.mp hy).2) (Finset.mem_erase.mp hy).1
    have dw : d ∣ ∑ x ∈ W, x := Finset.dvd_sum fun y hy => hd _ (wsub hy) (fun h => hw (h ▸ hy))
    rw [← he, ← Finset.sum_erase_add V (fun x => x) hv] at dw
    exact (Nat.dvd_add_right dv).mp dw
  rcases Finset.mem_union.mp ha with h|h
  · exact eliminate P Q h (Finset.disjoint_left.mp hpq h) Finset.subset_union_left Finset.subset_union_right hpqsum
  · exact eliminate Q P h (Finset.disjoint_right.mp hpq h) Finset.subset_union_right Finset.subset_union_left hpqsum.symm

private theorem two_part_add {a b t : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hv : a.factorization 2 = b.factorization 2) (ht : 2^t ∣ 2*a) :
    2^t ∣ a+b := by
  let v := a.factorization 2
  have htv : t ≤ v+1 := by
    have h := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) ha)).mp ht
    simpa [v, Nat.factorization_mul (by decide : 2 ≠ 0) ha, Nat.prime_two.factorization, add_comm] using h
  have hw (u : ℕ) (hu : u ≠ 0) (he : u.factorization 2 = v) : ∃ s : ℕ, u = 2^v*(2*s+1) := by
    have hd : 2^v ∣ u := (Nat.prime_two.pow_dvd_iff_le_factorization hu).mpr he.ge
    obtain ⟨c,hc⟩ := hd
    have hodd : ¬ 2 ∣ c := by
      intro hd
      obtain ⟨w,hw⟩ := hd
      apply Nat.pow_succ_factorization_not_dvd hu Nat.prime_two
      rw [he, pow_succ]
      exact ⟨w, by simpa [hw,mul_assoc] using hc⟩
    exact ⟨c/2, by convert hc using 2; omega⟩
  obtain ⟨u,hu⟩ := hw a ha rfl
  obtain ⟨w,hw⟩ := hw b hb hv.symm
  apply (pow_dvd_pow 2 htv).trans
  exact ⟨u+w+1, by rw [hu,hw,pow_succ]; ring⟩

private theorem cover_all {A : Set ℕ} {a b M : ℕ} (_ha : a ∈ A) (hb : b ∈ A)
    (hap : 0 < a) (hbp : 0 < b) (hne : a ≠ b) (hv : a.factorization 2 = b.factorization 2)
    (hev : ∀ n ≥ M, R A n = 2)
    (hod : ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ N, ∃ x ≥ N, x ∈ A \ {a} ∧ ¬q ∣ x) :
    ∀ r : ZMod (2*a), ∀ N : ℕ, ∃ T : Finset ℕ, (↑T : Set ℕ) ⊆ A \ {a} ∧
      N ≤ ∑ x ∈ T, x ∧ (∑ x ∈ T, (x : ZMod (2*a))) = r := by
  classical
  let m := 2*a
  have hm : 0 < m := by dsimp [m]; omega
  let : NeZero m := ⟨hm.ne'⟩
  let B := A \ {a}
  let H := tailGroup B m
  obtain ⟨t,htm,ht⟩ := tail_quotient B m hod
  have hab : (a : ZMod m) + b ∈ H := by
    rw [← Nat.cast_add]
    exact (ht _).mpr (two_part_add hap.ne' hbp.ne' hv htm)
  have h2a : (a : ZMod m) + a = 0 := by
    rw [← two_mul, ← Nat.cast_ofNat, ← Nat.cast_mul]
    exact ZMod.natCast_self m
  have hdiff : (a : ZMod m) - b ∈ H := by
    convert H.neg_mem hab using 1
    linear_combination h2a
  intro r N
  let n := (N+M+a+b+1)*m + r.val
  have hn : N+M+a+b+1 ≤ n := (Nat.le_mul_of_pos_right _ hm).trans (Nat.le_add_right ..)
  have hnpos : 0 < n := by omega
  have hrep : (witnesses A n).Nonempty := by
    apply Finset.card_pos.mp
    rw [← R_eq _ _ hnpos, hev n (by omega)]
    decide
  obtain ⟨T,hT⟩ := hrep
  obtain ⟨hT',hsum⟩ := mem_witnesses.mp hT
  have hres : (n : ZMod m) = r := by simp [n]
  have modify : ∃ V : Finset ℕ, (↑V : Set ℕ) ⊆ B ∧ N ≤ ∑ x ∈ V, x ∧
      (r - ∑ x ∈ V, (x : ZMod m)) ∈ H := by
    by_cases haT : a ∈ T
    · let U := T.erase a
      have hU : (↑U : Set ℕ) ⊆ B := fun _ h => ⟨hT' (Finset.mem_erase.mp h).2, (Finset.mem_erase.mp h).1⟩
      have hsU : (∑ x ∈ U, x) + a = n := (Finset.sum_erase_add T (fun x => x) haT).trans hsum
      have hrU : (∑ x ∈ U, (x : ZMod m)) + a = r := by
        rw [← hres, ← hsU]
        push_cast
        rfl
      by_cases hbU : b ∈ U
      · refine ⟨U.erase b, fun _ h => hU (Finset.mem_erase.mp h).2, ?_, ?_⟩
        · have hh := Finset.sum_erase_add U (fun x => x) hbU
          omega
        · have hh := Finset.sum_erase_add U (fun x => (x : ZMod m)) hbU
          convert hab using 1
          linear_combination -hrU - hh
      · refine ⟨insert b U, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl|h
          · exact ⟨hb,hne.symm⟩
          · exact hU h
        · rw [Finset.sum_insert hbU]
          omega
        · rw [Finset.sum_insert hbU]
          convert hdiff using 1
          linear_combination -hrU
    · refine ⟨T, fun x hx => ⟨hT' hx, fun h => haT (h ▸ hx)⟩, by omega, ?_⟩
      have hh : (∑ x ∈ T, (x : ZMod m)) = r := by
        rw [← hres, ← hsum, Nat.cast_sum]
      rw [hh,sub_self]
      exact H.zero_mem
  obtain ⟨V,hV,hNV,hrem⟩ := modify
  obtain ⟨U,hU,hu⟩ := hrem (V.sup id + 1)
  have hd : Disjoint V U := by
    apply Finset.disjoint_left.mpr
    intro x hx hu
    have hle : x ≤ V.sup id := Finset.le_sup (f := id) hx
    have := (hU x hu).2
    omega
  refine ⟨V ∪ U, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · exact hV hx
    · exact (hU x hx).1
  · rw [Finset.sum_union hd]
    omega
  · rw [Finset.sum_union hd, hu, add_sub_cancel]




private def weight (E : Finset ℕ) : ℕ := ∑ e ∈ E, e

private theorem wt_le {D E : Finset ℕ} (h : D ⊆ E) : weight D ≤ weight E :=
  Finset.sum_le_sum_of_subset h

private theorem prefix_expand (E : Finset ℕ) (B : Set ℕ)
    (hd : ∀ a ∈ E, a ∉ B) (n : ℕ) (hn : weight E ≤ n) :
    (witnesses (B ∪ E) n).card =
      ∑ U ∈ E.powerset, (witnesses B (n-weight U)).card := by
  induction E using Finset.induction_on generalizing n with
  | empty => simp [weight]
  | @insert a E ha ih =>
    have haB : a ∉ B := hd a (by simp)
    have hE : ∀ e ∈ E, e ∉ B := fun e he => hd e (Finset.mem_insert_of_mem he)
    have hw : weight (insert a E) = a + weight E := by simp [weight,ha]
    have hdiff : ((B ∪ (↑(insert a E) : Set ℕ)) \ {a}) = B ∪ E := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_insert]
      grind
    have hrec := remove_rec (A:=B ∪ (↑(insert a E) : Set ℕ)) (a:=a)
      (Or.inr (Finset.mem_insert_self ..)) (n-a)
    rw [hw] at hn
    rw [Nat.sub_add_cancel (by omega), hdiff, ih hE n (by omega), ih hE (n-a) (by omega)] at hrec
    rw [hrec, Finset.sum_powerset_insert ha]
    congr 1
    apply Finset.sum_congr rfl
    intro T hT
    have hat : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
    simp [weight,hat,Nat.sub_sub]

private theorem all_div_zero {B : Set ℕ} {q v : ℕ}
    (hB : ∀ x ∈ B, q ∣ x) (h : ¬ q ∣ v) : (witnesses B v).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro T hT
  obtain ⟨hsub,hs⟩ := mem_witnesses.mp hT
  exact h (hs ▸ Finset.dvd_sum (fun x hx => hB x (hsub hx)))

private def grp (q : ℕ) (E : Finset ℕ) (r : ℕ) := E.powerset.filter (fun T => weight T % q = r)

private theorem residue_expand (q : ℕ) (E : Finset ℕ) (B : Set ℕ)
    (hd : ∀ a ∈ E, a ∉ B) (hB : ∀ x ∈ B, q ∣ x) (n r : ℕ) (hn : weight E ≤ n)
    (hr : n % q = r) :
    (witnesses (B ∪ E) n).card =
      ∑ T ∈ grp q E r, (witnesses B (n-weight T)).card := by
  rw [prefix_expand E B hd n hn]
  dsimp only [grp]
  symm
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro T ht hnt
  apply all_div_zero hB
  intro hc
  have hle := (wt_le (Finset.mem_powerset.mp ht)).trans hn
  have he : n % q = weight T % q := by
    have hx := hc.modEq_zero_nat.add_right (weight T)
    simpa only [Nat.sub_add_cancel hle, zero_add, Nat.ModEq] using hx
  exact hnt (Finset.mem_filter.mpr ⟨ht,he.symm.trans hr⟩)


private theorem cross_count (q : ℕ) (E : Finset ℕ) (B : Set ℕ)
    (hd : ∀ a ∈ E, a ∉ B) (hB : ∀ x ∈ B, q ∣ x) (N : ℕ)
    (hev : ∀ n ≥ N, (witnesses (B ∪ E) n).card = 2)
    (r s X : ℕ) (hr : r < q) (hs : s < q)
    (hX : X ≡ r+s [MOD q]) (hlarge : N + 2*weight E ≤ X) :
    (grp q E s).card * 2 =
      ∑ V ∈ grp q E s, ∑ U ∈ grp q E r, (witnesses B (X-weight V-weight U)).card := by
  calc
    _ = ∑ _V ∈ grp q E s, 2 := by simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro V hV
      obtain ⟨hsub,hres⟩ := Finset.mem_filter.mp hV
      have hle := wt_le (Finset.mem_powerset.mp hsub)
      have hVs : weight V ≡ s [MOD q] := by
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt hs] using hres
      have hVr : X-weight V ≡ r [MOD q] := hVs.add_right_cancel (by
        rw [Nat.sub_add_cancel (by omega)]
        exact hX)
      have hrem : (X-weight V) % q = r := by
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt hr] using hVr
      rw [← hev (X-weight V) (by omega)]
      exact residue_expand q E B hd hB _ r (by omega) hrem

theorem odd_prime_exceptions (A : Set ℕ) (N : ℕ) (hev : ∀ n ≥ N, R A n = 2)
    (q : ℕ) (hq : q.Prime) (hodd : q ≠ 2) :
    {a | a ∈ A ∧ ¬ q ∣ a}.Infinite := by
  intro hf
  let E := hf.toFinset
  let B : Set ℕ := {a | a ∈ A ∧ q ∣ a}
  have hmem (a : ℕ) : a ∈ E ↔ a ∈ A ∧ ¬ q ∣ a := hf.mem_toFinset
  have hd : ∀ a ∈ E, a ∉ B := fun a ha hb => (hmem a |>.mp ha).2 hb.2
  have hB : ∀ x ∈ B, q ∣ x := fun _ hx => hx.2
  have hA : B ∪ (E : Set ℕ) = A := by
    ext a
    simp only [Set.mem_union, Finset.mem_coe, hmem, B, Set.mem_ofPred_eq]
    tauto
  have hev' (n : ℕ) (hn : n ≥ N+1) : (witnesses (B ∪ E) n).card = 2 := by
    rw [hA, ← R_eq _ _ (by omega)]
    exact hev _ (by omega)
  have hequal (r : ℕ) (hr : r<q) : (grp q E r).card = (grp q E 0).card := by
    let X := q*(N+1+2*weight E)+r
    have hlarge : N+1+2*weight E ≤ X :=
      (Nat.le_mul_of_pos_left _ hq.pos).trans (Nat.le_add_right _ _)
    have hX : X ≡ r [MOD q] := by simp [X,Nat.ModEq]
    have h₁ := cross_count q E B hd hB (N+1) hev' r 0 X hr hq.pos
      (by simpa using hX) hlarge
    have h₂ := cross_count q E B hd hB (N+1) hev' 0 r X hq.pos hr
      (by simpa using hX) hlarge
    rw [Finset.sum_comm] at h₁
    have hsum : (grp q E 0).card * 2 = (grp q E r).card * 2 := by
      rw [h₁,h₂]
      simp_rw [Nat.sub_sub]
      exact Finset.sum_congr rfl (fun U _ => Finset.sum_congr rfl (fun V _ => by rw [Nat.add_comm (weight U)]))
    omega
  have hcnt := Finset.card_eq_sum_card_fiberwise (s:=E.powerset) (t:=Finset.range q)
    (f:=fun T => weight T % q) (fun T _ => Finset.mem_range.mpr (Nat.mod_lt _ hq.pos))
  change E.powerset.card = ∑ r ∈ Finset.range q, (grp q E r).card at hcnt
  have hw : q ∣ 2^E.card := by
    use (grp q E 0).card
    rw [← Finset.card_powerset,hcnt]
    calc
      _ = ∑ _r ∈ Finset.range q, (grp q E 0).card := Finset.sum_congr rfl (fun r hr => hequal r (Finset.mem_range.mp hr))
      _ = _ := by simp
  exact hodd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hw))



theorem remove_eventually_one (A : Set ℕ) (a : ℕ) (_hpos : 0 < a) (ha : a ∈ A)
    (hpair : ∃ N, ∀ n ≥ N, R A n = 2)
    (coverage : ∀ r : ZMod (2*a), ∀ N : ℕ, ∃ T : Finset ℕ,
      (↑T : Set ℕ) ⊆ A \ {a} ∧ N ≤ ∑ x ∈ T,x ∧ (∑ x ∈ T,(x : ZMod (2*a))) = r) :
    ∃ N, ∀ n ≥ N, R (A \ {a}) n = 1 := by
  obtain ⟨N,hN⟩ := hpair
  let B := A \ {a}
  let f (n : ℕ) := (witnesses B n).card
  have recurrence (n:ℕ) (hn : N+1 ≤ n) : f (n+a) + f n = 2 := by
    change (witnesses (A \ {a}) (n+a)).card + (witnesses (A \ {a}) n).card = 2
    rw [← remove_rec ha n, ← R_eq _ _ (by omega)]
    exact hN _ (by omega)
  have periodic (n:ℕ) (hn : N+1 ≤ n) : f (n+2*a) = f n := by
    have h₁ := recurrence n hn
    have h₂ := recurrence (n+a) (by omega)
    rw [show n+a+a = n+2*a by omega] at h₂
    omega
  have iterate (n : ℕ) (hn : N+1 ≤ n) (k : ℕ) : f (n+(2*a)*k) = f n := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, periodic _ (by omega), ih]
  have positive (n : ℕ) (hn : N+1 ≤ n) : 0 < f n := by
    obtain ⟨T,hT,hge,hres⟩ := coverage (n : ZMod (2*a)) n
    let m := ∑ x ∈ T,x
    have hcast : (m : ZMod (2*a)) = n := by simpa only [m, Nat.cast_sum] using hres
    have hmod := (ZMod.natCast_eq_natCast_iff ..).mp hcast
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hge).mp hmod.symm
    have hm : m = n + (2*a)*k := by dsimp only [m] at *; omega
    rw [← iterate n hn k, ← hm]
    exact Finset.card_pos.mpr ⟨T,mem_witnesses.mpr ⟨hT,rfl⟩⟩
  refine ⟨N+1,?_⟩
  intro n hn
  have h₁ := positive n hn
  have h₂ := positive (n+a) (by omega)
  have hrec := recurrence n hn
  rw [R_eq _ _ (by omega)]
  change f n = 1
  omega


private theorem complete (A : Set ℕ) (hpos : ∀ a ∈ A, 0 < a) (he : ∃ N, ∀ n ≥ N, R A n = 2) :
    ∃ a ∈ A, ∃ N, ∀ n ≥ N, R (A \ {a}) n = 1 := by
  obtain ⟨M,hM⟩ := he
  obtain ⟨a,ha,b,hb,hne,hv⟩ := repeated A hpos (M+1) (by omega) (hM _ (by omega))
  refine ⟨a,ha,remove_eventually_one A a (hpos _ ha) ha ⟨M,hM⟩ ?_⟩
  apply cover_all ha hb (hpos _ ha) (hpos _ hb) hne hv hM
  intro q hq hodd N
  obtain ⟨x,hx,hx'⟩ := (odd_prime_exceptions A M hM q hq hodd).exists_gt (max a N)
  exact ⟨x, by omega, ⟨hx.1, fun (h : x = a) => by omega⟩, hx.2⟩

end
end OMA.MO488676

theorem OMA.solution : type_of% @OMA.S_mo_488676.main := OMA.MO488676.complete
