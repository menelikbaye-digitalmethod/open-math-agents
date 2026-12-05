import FormalConjectures.ErdosProblems.«425»
import Mathlib

/-! Removing integers with a prime factor above the smoothness cutoff leaves
a finite incidence problem for the middle primes and an extremum with no
prime-counting main term. -/

namespace OMA.R_Erdos425_erdos_425_parts_i_R2
open Erdos425 Filter Asymptotics Real
open scoped Topology


private lemma edge_count (E : Finset (ℕ × ℕ)) (P Q : Finset ℕ)
    (hmem : ∀ x ∈ E, x.1 ∈ P ∧ x.2 ∈ Q)
    (hpair : ∀ p q u v, (p,u) ∈ E → (p,v) ∈ E → (q,u) ∈ E → (q,v) ∈ E →
      u ≠ v → p=q) :
    E.card ≤ P.card + Q.card^2 := by
  classical
  let f (p : ℕ) := if h : ∃ u, (p,u) ∈ E then h.choose else 0
  have hf (p u : ℕ) (hu : (p,u) ∈ E) : (p,f p) ∈ E := by
    have h : ∃ u, (p,u) ∈ E := ⟨u,hu⟩
    simpa only [f, dif_pos h] using h.choose_spec
  let root (x : ℕ × ℕ) := x.2 = f x.1
  have hroot : (E.filter root).card ≤ P.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · exact fun x hx => (hmem _ (Finset.mem_filter.mp hx).1).1
    · intro x hx y hy hxy
      apply Prod.ext hxy
      exact (Finset.mem_filter.mp hx).2.trans ((congrArg f hxy).trans
        (Finset.mem_filter.mp hy).2.symm)
  have hextra : (E.filter (fun x => ¬ root x)).card ≤ (Q ×ˢ Q).card := by
    apply Finset.card_le_card_of_injOn (fun x : ℕ × ℕ => (f x.1,x.2))
    · intro x hx
      obtain ⟨hx,_⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_product.mpr ⟨(hmem _ (hf _ _ hx)).2,(hmem _ hx).2⟩
    · rintro ⟨p,u⟩ hx ⟨q,v⟩ hy hxy
      obtain ⟨hx,hne⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy,_⟩ := Finset.mem_filter.mp hy
      have hfg : f p = f q := congrArg Prod.fst hxy
      have huv : u = v := congrArg Prod.snd hxy
      subst v
      have hq : (q,f p) ∈ E := hfg ▸ hf q u hy
      exact Prod.ext (hpair _ _ _ _ hx (hf _ _ hx) hy hq hne) rfl
  rw [Finset.card_product, ← sq] at hextra
  exact (E.card_filter_add_card_filter_not root).symm ▸ Nat.add_le_add hroot hextra

private lemma no_rectangle {A : Finset ℕ} (hA : PairProductDistinct A)
    {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hu : 0 < u) (hv : 0 < v) (huq : u < q) (hvp : v < p)
    (hpu : p*u ∈ A) (hpv : p*v ∈ A) (hqu : q*u ∈ A) (hqv : q*v ∈ A)
    (huv : u ≠ v) : p=q := by
  by_contra hne
  have neq₁ : p*u ≠ q*v := by
    intro h
    have hdiv : p ∣ q*v := h ▸ dvd_mul_right p u
    rcases hp.dvd_mul.mp hdiv with hd|hd
    · exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
    · exact (Nat.not_le_of_gt hvp) (Nat.le_of_dvd hv hd)
  have neq₂ : p*v ≠ q*u := by
    intro h
    have hdiv : q ∣ p*v := h.symm ▸ dvd_mul_right q u
    rcases hq.dvd_mul.mp hdiv with hd|hd
    · exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm
    · have hdiv' : p ∣ q*u := h ▸ dvd_mul_right p v
      rcases hp.dvd_mul.mp hdiv' with hdp|hdu
      · exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdp)
      · have he := Nat.le_of_dvd hu hdu
        have he' := Nat.le_of_dvd hv hd
        omega
  have hstrict : RProductsDistinct 2 A := rProductsDistinct_two.symm ▸ hA
  have hsets : ({p*u,q*v} : Finset ℕ) = {p*v,q*u} :=
    hstrict (by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using ⟨hpu,hqv⟩)
      (by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using ⟨hpv,hqu⟩)
      (Finset.card_pair neq₁) (Finset.card_pair neq₂)
      (by rw [Finset.prod_pair neq₁, Finset.prod_pair neq₂]; simp only [id_eq]; ring)
  have hem : p*u ∈ ({p*v,q*u} : Finset ℕ) := hsets ▸ (by simp)
  rcases Finset.mem_insert.mp hem with h|h
  · exact huv (Nat.eq_of_mul_eq_mul_left hp.pos h)
  · exact hne (Nat.eq_of_mul_eq_mul_right hu (Finset.mem_singleton.mp h))

private lemma large_prime_count {n t : ℕ} (hnt : n ≤ t^3) (A : Finset ℕ)
    (hI : A ⊆ Finset.Icc 1 n) (hA : PairProductDistinct A)
    (hlarge : ∀ a ∈ A, ∃ p : ℕ, p.Prime ∧ t^2 < p ∧ p ∣ a) :
    A.card ≤ Nat.primeCounting n + t^2 := by
  classical
  let P := Nat.primesLE n
  let Q := Finset.Icc 1 t
  let E := (P ×ˢ Q).filter (fun x => t^2 < x.1 ∧ x.1*x.2 ∈ A)
  have hedge {p u : ℕ} (h : (p,u) ∈ E) :
      p.Prime ∧ 0 < u ∧ u ≤ t ∧ t^2 < p ∧ p*u ∈ A := by
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp h
    obtain ⟨hP,hQ⟩ := Finset.mem_product.mp hm
    exact ⟨(Nat.mem_primesLE.mp hP).2, (Finset.mem_Icc.mp hQ).1,
      (Finset.mem_Icc.mp hQ).2, he⟩
  have hpair : ∀ p q u v, (p,u) ∈ E → (p,v) ∈ E → (q,u) ∈ E → (q,v) ∈ E →
      u ≠ v → p=q := by
    intro p q u v hp₁ hp₂ hq₁ hq₂ huv
    obtain ⟨hp,hu,hut,hpt,hpu⟩ := hedge hp₁
    obtain ⟨_,hv,hvt,_,hpv⟩ := hedge hp₂
    obtain ⟨hq,_,_,hqt,hqu⟩ := hedge hq₁
    have h₀ : t ≤ t^2 := Nat.le_self_pow (by decide) t
    exact no_rectangle hA hp hq hu hv (by omega) (by omega) hpu hpv hqu (hedge hq₂).2.2.2.2 huv
  have hcard := edge_count E P Q (fun x hx => Finset.mem_product.mp (Finset.mem_filter.mp hx).1) hpair
  have hsub : A ⊆ E.image (fun x => x.1*x.2) := by
    intro a ha
    obtain ⟨p,hp,hpt,u,rfl⟩ := hlarge a ha
    obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp (hI ha)
    have hu : 0 < u := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hpos
    have hpn : p ≤ n := le_trans (by simpa using Nat.mul_le_mul_left p hu) hle
    have hut : u ≤ t := by
      by_contra! hg
      have htg := Nat.mul_lt_mul_of_pos_right hpt hu
      nlinarith [Nat.mul_le_mul_left (t^2) hg.le]
    refine Finset.mem_image.mpr ⟨(p,u),Finset.mem_filter.mpr ⟨?_,hpt,ha⟩,rfl⟩
    exact Finset.mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨hpn,hp⟩, Finset.mem_Icc.mpr ⟨hu,hut⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  simpa [P,Q,Nat.primesLE_card_eq_primeCounting] using h1.trans hcard

private lemma split_large_prime {n t : ℕ} (hnt : n ≤ t^3) (A : Finset ℕ)
    (hI : A ⊆ Finset.Icc 1 n) (hA : PairProductDistinct A) :
    ∃ B : Finset ℕ, B ⊆ A ∧ (∀ a ∈ B, ∀ p : ℕ, p.Prime → p ∣ a → p ≤ t^2) ∧
      A.card ≤ B.card + Nat.primeCounting n + t^2 := by
  classical
  let bad (a : ℕ) := ∃ p : ℕ, p.Prime ∧ t^2 < p ∧ p ∣ a
  let S := A.filter bad
  let B := A.filter (fun a => ¬bad a)
  have hs : S ⊆ A := Finset.filter_subset _ _
  have hb : B ⊆ A := Finset.filter_subset _ _
  have hS : PairProductDistinct S :=
    fun _ _ _ _ ha hb' hc hd => hA (hs ha) (hs hb') (hs hc) (hs hd)
  have hsc := large_prime_count hnt S (hs.trans hI) hS
    (fun a ha => (Finset.mem_filter.mp ha).2)
  refine ⟨B,hb,?_,?_⟩
  · intro a ha p hp hpa
    by_contra! h
    exact (Finset.mem_filter.mp ha).2 ⟨p,hp,h,hpa⟩
  · have he : S.card + B.card = A.card := A.card_filter_add_card_filter_not bad
    omega

private theorem sorted_of_common_factor {a b c d : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hab : a < b) (hcd : c < d) (he : a*b = c*d)
    (h : a = c ∨ a = d ∨ b = c ∨ b = d) : a = c ∧ b = d := by
  rcases h with h | h | h | h
  · subst c
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left ha he⟩
  · subst d
    rw [Nat.mul_comm c a] at he
    have := Nat.eq_of_mul_eq_mul_left ha he
    omega
  · subst b
    rw [Nat.mul_comm a c] at he
    have := Nat.eq_of_mul_eq_mul_left hc he
    omega
  · subst d
    exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) he, rfl⟩

private theorem smooth_prime_extension {A P : Finset ℕ} (hA : PairProductDistinct A)
    (hpos : ∀ x ∈ A, 0 < x) (hpr : ∀ p ∈ P, p.Prime)
    (hfresh : ∀ p ∈ P, ∀ x ∈ A, ¬ p ∣ x) : PairProductDistinct (A ∪ P) := by
  have divisor {p x : ℕ} (hp : p ∈ P) (hx : x ∈ A ∪ P) (hd : p ∣ x) : p = x := by
    rcases Finset.mem_union.mp hx with h | h
    · exact (hfresh p hp x h hd).elim
    · exact (Nat.dvd_prime_two_le (hpr x h) (hpr p hp).two_le).mp hd
  have hits {p x y : ℕ} (hp : p ∈ P) (hx : x ∈ A ∪ P) (hy : y ∈ A ∪ P)
      (hd : p ∣ x*y) : p = x ∨ p = y :=
    ((hpr p hp).dvd_mul.mp hd).imp (divisor hp hx) (divisor hp hy)
  have pos {x : ℕ} (hx : x ∈ A ∪ P) : 0 < x :=
    (Finset.mem_union.mp hx).elim (hpos x) (fun hp => (hpr x hp).pos)
  intro a b c d ha hb hc hd hab hcd he
  by_cases haa : a ∈ A
  · by_cases hba : b ∈ A
    · by_cases hca : c ∈ A
      · by_cases hda : d ∈ A
        · exact hA haa hba hca hda hab hcd he
        · have h := hits ((Finset.mem_union.mp hd).resolve_left hda) ha hb
            (he ▸ dvd_mul_left d c)
          apply sorted_of_common_factor (pos ha) (pos hc) hab hcd he
          omega
      · have h := hits ((Finset.mem_union.mp hc).resolve_left hca) ha hb
          (he ▸ dvd_mul_right c d)
        apply sorted_of_common_factor (pos ha) (pos hc) hab hcd he
        omega
    · have h := hits ((Finset.mem_union.mp hb).resolve_left hba) hc hd
          (he ▸ dvd_mul_left b a)
      apply sorted_of_common_factor (pos ha) (pos hc) hab hcd he
      omega
  · have h := hits ((Finset.mem_union.mp ha).resolve_left haa) hc hd
        (he ▸ dvd_mul_right a b)
    apply sorted_of_common_factor (pos ha) (pos hc) hab hcd he
    omega

private theorem smooth_extension_lower {N M : ℕ} (hMN : M ≤ N) {A : Finset ℕ}
    (hAN : A ⊆ Finset.Icc 1 N) (hA : PairProductDistinct A)
    (hsmooth : ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → p ≤ M) :
    A.card + Nat.primeCounting N ≤ pairProductExtremal N + Nat.primeCounting M := by
  classical
  let P := Nat.primesLE N \ Nat.primesLE M
  have hp_char {p : ℕ} (hp : p ∈ P) : p.Prime ∧ M < p ∧ p ≤ N := by
    have h := Finset.mem_sdiff.mp hp
    have h' := Nat.mem_primesLE.mp h.1
    exact ⟨h'.2, lt_of_not_ge (fun hle => h.2 (Nat.mem_primesLE.mpr ⟨hle, h'.2⟩)), h'.1⟩
  have fresh : ∀ p ∈ P, ∀ a ∈ A, ¬ p ∣ a := by
    intro p hp a ha hd
    exact (hp_char hp).2.1.not_ge (hsmooth a ha p (hp_char hp).1 hd)
  have hdis : Disjoint A P := by
    apply Finset.disjoint_left.mpr
    intro x hx hp
    exact fresh x hp x hx dvd_rfl
  have hsub : A ∪ P ⊆ Finset.Icc 1 N := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hAN h
    · exact Finset.mem_Icc.mpr ⟨(hp_char h).1.pos, (hp_char h).2.2⟩
  have hsid := smooth_prime_extension hA (fun a ha => (Finset.mem_Icc.mp (hAN ha)).1)
    (fun p hp => (hp_char hp).1) fresh
  have hbound : (A ∪ P).card ≤ pairProductExtremal N := by
    apply Nat.le_findGreatest
    · simpa using Finset.card_le_card hsub
    · exact ⟨A ∪ P, hsub, hsid, rfl⟩
  have count := Finset.card_sdiff_add_card_eq_card (Nat.primesLE_mono hMN)
  change P.card + (Nat.primesLE M).card = (Nat.primesLE N).card at count
  simp only [Nat.primesLE_card_eq_primeCounting] at count
  rw [Finset.card_union_of_disjoint hdis] at hbound
  omega

private theorem fifteenth_cutoff (n : ℕ) : n ≤ (⌊(n:ℝ)^((1:ℝ)/15)⌋₊ + 1)^15 := by
  have h : (n:ℝ)^((1:ℝ)/15) ≤ ((⌊(n:ℝ)^((1:ℝ)/15)⌋₊ + 1 : ℕ):ℝ) := by
    simpa using (Nat.lt_floor_add_one ((n:ℝ)^((1:ℝ)/15))).le
  have H := pow_le_pow_left₀ (by positivity) h 15
  rw [← Real.rpow_mul_natCast (by positivity)] at H
  norm_num at H
  exact_mod_cast H

private theorem fifteenth_cutoff_error :
    Tendsto (fun n : ℕ =>
      (3 * ((⌊(n:ℝ)^((1:ℝ)/15)⌋₊ + 1 : ℕ):ℝ)^11 + 1) /
      ((n:ℝ)^((3:ℝ)/4) * (Real.log n)^(-(3:ℝ)/2))) atTop (𝓝 0) := by
  have hlog : (fun x : ℝ => (Real.log x) ^ ((3:ℝ)/2)) =o[atTop]
      (fun x : ℝ => x ^ ((1:ℝ)/60)) :=
    isLittleO_log_rpow_rpow_atTop _ (by norm_num)
  have h := (hlog.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul 6145
  rw [mul_zero] at h
  apply squeeze_zero' _ _ h
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog0 : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hn0 : 0 < (n:ℝ) := lt_of_lt_of_le zero_lt_one hn1
    have hlog0 : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    let x : ℝ := (n:ℝ)^((1:ℝ)/15)
    have hx : 1 ≤ x := Real.one_le_rpow hn1 (by norm_num)
    have hf : (⌊x⌋₊:ℝ) ≤ x := Nat.floor_le (by linarith)
    have hpow : ((⌊x⌋₊:ℝ)+1)^11 ≤ (2*x)^11 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 11
    have hpow1 : 1 ≤ x^11 := one_le_pow₀ hx
    have hs : 3 * ((⌊x⌋₊+1 : ℕ):ℝ)^11 + 1 ≤ 6145*x^11 := by
      push_cast
      rw [mul_pow] at hpow
      linarith only [hpow, hpow1]
    change _ ≤ 6145 * ((Real.log (n:ℝ))^((3:ℝ)/2) / (n:ℝ)^((1:ℝ)/60))
    calc
      _ ≤ (6145*x^11) / ((n:ℝ)^((3:ℝ)/4) * (Real.log n)^(-(3:ℝ)/2)) :=
        div_le_div_of_nonneg_right hs (by positivity)
      _ = _ := by
        have he : (n:ℝ)^((3:ℝ)/4) = x^11 * (n:ℝ)^((1:ℝ)/60) := by
          dsimp only [x]
          rw [← Real.rpow_mul_natCast hn0.le, ← Real.rpow_add hn0]
          norm_num
        rw [he, show -(3:ℝ)/2 = -((3:ℝ)/2) by ring, Real.rpow_neg hlog0.le]
        have hxp : 0 < x := by linarith
        field_simp

private theorem maximal_witness (n : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ PairProductDistinct A ∧ A.card = pairProductExtremal n := by
  classical
  apply Nat.findGreatest_spec (P := fun m => ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧
    PairProductDistinct A ∧ A.card = m) (Nat.zero_le n)
  exact ⟨∅, Finset.empty_subset _, by simp [PairProductDistinct], rfl⟩

private theorem pairProduct_subset {A B : Finset ℕ} (h : PairProductDistinct A) (hs : B ⊆ A) :
    PairProductDistinct B := by
  intro a b c d ha hb hc hd
  exact h (hs ha) (hs hb) (hs hc) (hs hd)



private theorem augment (n T : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 n)
    (hs : PairProductDistinct A) (hsm : ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → p ≤ T) :
    A.card + Nat.primeCounting n ≤ pairProductExtremal n + T + 1 := by
  classical
  have hpi (m : ℕ) : Nat.primeCounting m ≤ m + 1 := Nat.count_le _
  by_cases hm : T ≤ n
  · have h := smooth_extension_lower hm hA hs hsm
    have := hpi T
    omega
  · have hc : A.card ≤ pairProductExtremal n := by
      apply Nat.le_findGreatest
      · simpa using Finset.card_le_card hA
      · exact ⟨A,hA,hs,rfl⟩
    have := hpi n
    omega

/-- A positive normalized limit for the extremum restricted to integers with small prime factors. -/
def H1 : Prop :=
  let t := fun n : ℕ => ⌊(n : ℝ) ^ ((1 : ℝ)/15)⌋₊ + 1
  ∃ G : ℕ → ℕ, (∀ n, IsGreatest {s : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧
      PairProductDistinct A ∧ (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → p ≤ (t n)^9) ∧
      A.card = s} (G n)) ∧ ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
        (G n : ℝ) / ((n : ℝ)^((3 : ℝ)/4) * (Real.log n)^(-(3 : ℝ)/2))) atTop (𝓝 c)

/-- Middle-sized prime factors correspond to a rectangle-free incidence graph
with at most g^10 prime labels and g^6 cofactor labels. -/
def H2 : Prop := ∀ n g : ℕ, n ≤ g^15 → ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 n →
    PairProductDistinct B → (∀ a ∈ B, ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ g^9 < p ∧ p ≤ g^10) →
    B.card ≤ g^10 + g^11

theorem main : H1 → H2 → type_of% @Erdos425.erdos_425.parts.i := by
  classical
  let t := fun n : ℕ => ⌊(n : ℝ)^((1:ℝ)/15)⌋₊ + 1
  let D := fun n : ℕ => (n : ℝ)^((3 : ℝ)/4) * (Real.log n)^(-(3 : ℝ)/2)
  have error_small : Tendsto (fun n : ℕ => ((3*(t n)^11+1 : ℕ) : ℝ) / D n) atTop (𝓝 0) := by
    simpa only [t, D, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
      using fifteenth_cutoff_error
  rintro ⟨G, hg, c, hc, hlim⟩ hcut
  refine ⟨c, hc, ?_⟩
  have hbounds (n : ℕ) :
      G n + Nat.primeCounting n ≤ pairProductExtremal n + 3*(t n)^11 + 1 ∧
      pairProductExtremal n ≤ G n + Nat.primeCounting n + 3*(t n)^11 := by
    have ht : 0 < t n := Nat.succ_pos _
    have h9 : (t n)^9 ≤ (t n)^11 := Nat.pow_le_pow_right ht (by decide)
    have h10 : (t n)^10 ≤ (t n)^11 := Nat.pow_le_pow_right ht (by decide)
    constructor
    · obtain ⟨A, hA, hs, hsm, hcard⟩ := (hg n).1
      have hb := augment n ((t n)^9) A hA hs hsm
      omega
    · obtain ⟨A, hA, hs, hcard⟩ := maximal_witness n
      have hn := fifteenth_cutoff n
      change n ≤ (t n)^15 at hn
      obtain ⟨B, hBA, hBsm, hBcard⟩ := split_large_prime (t := (t n)^5)
        (by simpa only [← pow_mul] using hn) A hA hs
      simp only [← pow_mul, show 5 * 2 = 10 by decide] at hBsm hBcard
      have hBI := hBA.trans hA
      have hBS := pairProduct_subset hs hBA
      let P := fun a : ℕ => ∀ p : ℕ, p.Prime → p ∣ a → p ≤ (t n)^9
      have hsmall : (B.filter P).card ≤ G n := (hg n).2
        ⟨_, (Finset.filter_subset _ _).trans hBI, pairProduct_subset hBS (Finset.filter_subset _ _),
         fun _ hh => (Finset.mem_filter.mp hh).2, rfl⟩
      have hbig := hcut n (t n) hn (B.filter (fun a => ¬ P a))
        ((Finset.filter_subset _ _).trans hBI) (pairProduct_subset hBS (Finset.filter_subset _ _)) (by
          intro a ha
          have h := (Finset.mem_filter.mp ha).2
          simp only [P, not_forall, not_le] at h
          obtain ⟨p,hp,hpa,hgt⟩ := h
          exact ⟨p,hp,hpa,hgt,hBsm a (Finset.mem_filter.mp ha).1 p hp hpa⟩)
      have hsplit := B.card_filter_add_card_filter_not P
      omega
  change Tendsto (fun n : ℕ => ((pairProductExtremal n : ℝ) - Nat.primeCounting n) / D n) atTop (𝓝 c)
  have hlow := hlim.sub error_small
  have hupp := hlim.add error_small
  rw [sub_zero] at hlow
  rw [add_zero] at hupp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp
  · filter_upwards [eventually_ge_atTop 2] with n hn
    change (G n : ℝ) / D n - _ / D n ≤ _
    rw [← sub_div]
    have hpos : 0 < D n := by
      dsimp [D]
      exact mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _)
        (Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega))) _)
    apply div_le_div_of_nonneg_right _ hpos.le
    have hnat := (hbounds n).1
    exact_mod_cast (show (G n : ℤ) - ((3*(t n)^11+1 : ℕ) : ℤ) ≤
      (pairProductExtremal n : ℤ) - Nat.primeCounting n by omega)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    change _ ≤ (G n : ℝ) / D n + _ / D n
    rw [← add_div]
    have hpos : 0 < D n := by
      dsimp [D]
      exact mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _)
        (Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega))) _)
    apply div_le_div_of_nonneg_right _ hpos.le
    have hnat := (hbounds n).2
    exact_mod_cast (show (pairProductExtremal n : ℤ) - Nat.primeCounting n ≤
      (G n : ℤ) + ((3*(t n)^11+1 : ℕ) : ℤ) by omega)
end OMA.R_Erdos425_erdos_425_parts_i_R2
