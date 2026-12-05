import OMAStatements.S_oeis_a356850

/-!
# Shannon’s prime-factor coprimality sequence is a permutation

STATUS: NEW. Scott R. Shannon’s OEIS A356850 uses the number of prime factors
of the candidate, counted with multiplicity, as the backward window.
We adapt the record argument and the elementary counting estimates from
Mapika’s A356903 divisor-window proof, public commit 8afcbe2cd2ea72e50c76a365b35ee3c94562fde5.
The two windows are different. Bounding the prime-factor window by B bounds the
number of divisors by 2^B, while every eligible rough candidate with at most L
divisors has a window of length at most L. These two implications allow the
same estimates to control the actual sequence defined in the registered source.
Source: https://oeis.org/A356850
-/

open Finset
namespace FactorWindow
open ArithmeticFunction
open scoped ArithmeticFunction.Omega

abbrev Omega := OMA.S_oeis_a356850.Omega
noncomputable abbrev next := OMA.S_oeis_a356850.next
noncomputable abbrev terms := OMA.S_oeis_a356850.terms

/-- Extend by zero solely for the auxiliary injectivity and escape lemmas. -/
noncomputable def a (n : ℕ) := if n = 0 then 0 else (terms n).reverse.getD (n-1) 0

theorem prime_mul_divisors {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    (p*m).divisors.card ≤ 2*m.divisors.card := by
  have inc : (p*m).divisors ⊆ m.divisors ∪ m.divisors.image (p*·) := by
    intro d hd
    obtain ⟨hdiv,_⟩ := Nat.mem_divisors.mp hd
    by_cases hpd : p∣d
    · obtain ⟨s,rfl⟩ := hpd
      exact mem_union_right _ (mem_image.mpr ⟨s,Nat.mem_divisors.mpr
        ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos hdiv,hm.ne'⟩,rfl⟩)
    · exact mem_union_left _ (Nat.mem_divisors.mpr
        ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hdiv,hm.ne'⟩)
  have h := (card_le_card inc).trans (card_union_le _ _)
  have g : (m.divisors.image (p*·)).card ≤ m.divisors.card := card_image_le
  omega

theorem omega_le_tau (n : ℕ) : Ω n ≤ n.divisors.card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · interval_cases n <;> simp
    let p := n.minFac
    let d := n/p
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hdvd : p ∣ n := Nat.minFac_dvd n
    have he : d*p = n := Nat.div_mul_cancel hdvd
    have hd : d < n := Nat.div_lt_self (by omega) hp.one_lt
    have hdpos : d ≠ 0 := by intro hz; simp [hz] at he; omega
    have hdiv := card_le_card (Nat.divisors_subset_properDivisors (by omega : n ≠ 0)
      (Nat.div_dvd_of_dvd hdvd) hd.ne)
    change d.divisors.card ≤ n.properDivisors.card at hdiv
    have hcards : n.divisors.card = n.properDivisors.card+1 := by
      rw [← Nat.insert_self_properDivisors (by omega : n≠0),card_insert_of_notMem Nat.self_notMem_properDivisors]
    have ho : Ω n = Ω d + 1 := by rw [← he,cardFactors_mul hdpos hp.ne_zero,cardFactors_apply_prime hp]
    have := ih d hd
    omega

theorem tau_le_power (n : ℕ) : n.divisors.card ≤ 2 ^ Omega n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · interval_cases n <;> simp [Omega, OMA.S_oeis_a356850.Omega]
    let p := n.minFac
    let d := n/p
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have he : d*p = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
    have hd : d < n := Nat.div_lt_self (by omega) hp.one_lt
    have hdpos : 0 < d := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at he; omega
    have ho : Ω n = Ω d + 1 := by
      rw [← he,cardFactors_mul hdpos.ne' hp.ne_zero,cardFactors_apply_prime hp]
    change n.divisors.card ≤ 2 ^ (Ω n)
    rw [ho,pow_succ]
    calc
      n.divisors.card = (p*d).divisors.card := by rw [mul_comm p d,he]
      _ ≤ 2*d.divisors.card := prime_mul_divisors hp hdpos
      _ ≤ _ := by have := ih d hd; change d.divisors.card ≤ 2 ^ (Ω d) at this; omega

end FactorWindow
open FactorWindow

namespace Shannon


def Admissible (l : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ l ∧ ∀ j, j < (Omega m) → j < l.length → Nat.Coprime m (l.getD j 0)

private theorem next_as_inf (l : List ℕ) : next l = sInf {m : ℕ | Admissible l m} := by
  unfold FactorWindow.next OMA.S_oeis_a356850.next
  congr 1
  ext m
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h j hw hl
    rw [List.getD_eq_getElem _ _ hl]
    exact h _ (List.mem_take_iff_getElem.mpr ⟨j,lt_min hw hl,rfl⟩)
  · intro h x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_take_iff_getElem.mp hx
    exact (List.getD_eq_getElem _ _ (lt_of_lt_of_le hj (min_le_right ..))) ▸
      h j (lt_of_lt_of_le hj (min_le_left ..)) (lt_of_lt_of_le hj (min_le_right ..))

theorem next_le {l : List ℕ} {m : ℕ} (hm : Admissible l m) : next l ≤ m :=
  next_as_inf l ▸ Nat.sInf_le (s := {x : ℕ | Admissible l x}) hm

private theorem next_spec {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) :
    Admissible l (next l) := by
  rw [next_as_inf]
  change sInf {x : ℕ | Admissible l x} ∈ {x : ℕ | Admissible l x}
  apply Nat.sInf_mem
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (l.sum + 1)
  refine ⟨p, hp.pos, fun hm => ?_, fun j _ hj => ?_⟩
  · have := List.le_sum_of_mem hm
    omega
  · rw [List.getD_eq_getElem _ _ hj, hp.coprime_iff_not_dvd]
    have hm := List.getElem_mem hj
    have := List.le_sum_of_mem hm
    exact fun hd => (by omega : ¬p ≤ l[j]).elim (Nat.le_of_dvd (hl _ hm) hd)

theorem terms_pos (k) : ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => simp [FactorWindow.terms, OMA.S_oeis_a356850.terms]
  | succ k ih =>
    intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · subst x; exact (next_spec ih).1
    · exact ih _ hx

theorem terms_length (k) : (terms k).length = k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [FactorWindow.terms, OMA.S_oeis_a356850.terms, ih]

private noncomputable def term : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | k+3 => next (terms k)

private theorem terms_get (k j : ℕ) (hj : j < k+2) :
    (terms k).getD j 0 = term (k+2-j) := by
  induction k generalizing j with
  | zero =>
    interval_cases j <;> rfl
  | succ k ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simpa only [FactorWindow.terms, OMA.S_oeis_a356850.terms, List.getD_cons_succ, Nat.succ_sub_succ_eq_sub] using
        ih j (by omega)

private theorem a_eq_term (n : ℕ) : a n = term n := by
  by_cases hn : n = 0
  · subst n; rfl
  · simp only [a, if_neg hn]
    have h : n - 1 < (terms n).reverse.length := by simp [terms_length]; omega
    rw [List.getD_eq_getElem _ _ h, List.getElem_reverse]
    rw [← List.getD_eq_getElem (terms n) 0 (by rw [terms_length]; omega)]
    rw [terms_length, terms_get n _ (by omega)]
    congr 1; omega

theorem get_previous (k j : ℕ) (hj : j < k+2) :
    (terms k).getD j 0 = a (k+2-j) := (terms_get k j hj).trans (a_eq_term _).symm

theorem next_term (k : ℕ) : a (k+3) = next (terms k) := a_eq_term _

@[simp] theorem a_one : a 1 = 1 := a_eq_term _
@[simp] theorem a_two : a 2 = 2 := a_eq_term _

theorem earlier_mem {k s : ℕ} (hs : 0 < s) (hk : s ≤ k+2) : a s ∈ terms k := by
  have hj : k+2-s < k+2 := by omega
  have hg := get_previous k (k+2-s) hj
  have hr : k+2-(k+2-s) = s := by omega
  rw [hr, List.getD_eq_getElem _ _ (by rw [terms_length]; omega)] at hg
  exact hg ▸ List.getElem_mem _

theorem mem_terms {k x : ℕ} : x ∈ terms k ↔ ∃ s, 0 < s ∧ s ≤ k+2 ∧ a s = x := by
  constructor
  · intro hx
    obtain ⟨⟨i, hi⟩, he⟩ := List.mem_iff_get.mp hx
    have ht : i < k+2 := by simpa [terms_length] using hi
    refine ⟨k+2-i, by omega, by omega, ?_⟩
    rw [← get_previous k i ht, List.getD_eq_getElem _ _ hi]
    exact he
  · rintro ⟨s, hs, hk, rfl⟩
    exact earlier_mem hs hk

theorem positive {n : ℕ} (hn : 0 < n) : 0 < a n :=
  terms_pos n _ (earlier_mem hn (by omega))

theorem injective_pos : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  suffices step : ∀ s t, 0 < s → s < t → a s ≠ a t by
    intro s hs t ht he
    rcases lt_trichotomy s t with h | h | h
    · exact (step s t hs h he).elim
    · exact h
    · exact (step t s ht h he.symm).elim
  intro s t hs hst
  by_cases ht : t < 3
  · have h : s = 1 ∧ t = 2 := by omega
    simp [h.1,h.2]
  · obtain ⟨k, rfl⟩ : ∃ k, t = k+3 := ⟨t-3, by omega⟩
    rw [next_term]
    intro he
    exact (next_spec (terms_pos k)).2.1 (he ▸ earlier_mem hs (by omega))

theorem spacing {p s t : ℕ} (hp : p.Prime) (hs : 0 < s) (hlt : s < t)
    (hps : p ∣ a s) (hpt : p ∣ a t) : Omega (a t) < t-s := by
  by_contra! hh
  by_cases ht : t < 3
  · have hs1 : s = 1 := by omega
    simp [hs1] at hps
    exact hp.ne_one hps
  · obtain ⟨k, rfl⟩ : ∃ k, t = k+3 := ⟨t-3, by omega⟩
    let j := k+2-s
    have hj : j < k+2 := by dsimp [j]; omega
    have hjd : j < Omega (next (terms k)) := by rw [← next_term]; dsimp [j]; omega
    have hc := (next_spec (terms_pos k)).2.2 j hjd (by rwa [terms_length])
    rw [get_previous _ _ hj, ← next_term] at hc
    have : k+2-j = s := by dsimp [j]; omega
    rw [this] at hc
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpt hps)

end Shannon


namespace Shannon
open Filter
noncomputable section

def count (p n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i => p ∣ a (i+1))).card

theorem exists_stretch (h : ∀ p : ℕ, p.Prime → ∀ D : ℕ, ∃ N, ∀ n ≥ N, D * count p n ≤ n)
    {m w : ℕ} (hm : 0 < m) (hw : 0 < w) (L : ℕ) :
    ∃ b ≥ L, ∀ j < w, m.Coprime (a (b+j+1)) := by
  classical
  let P := m.primeFactors
  let D := 2*(P.card+1)*w
  have hev : ∀ᶠ n : ℕ in atTop, ∀ p ∈ P, D * count p n ≤ n := by
    rw [eventually_all_finset]
    intro p hp
    exact eventually_atTop.mpr (h p (Nat.mem_primeFactors.mp hp).1 D)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let k := N + L + 1
  let n := (2*k)*w
  have hk : 0 < k := by dsimp [k]; omega
  have hnk : k ≤ n := by dsimp [n]; nlinarith
  have hL : L ≤ k*w := by dsimp [k]; nlinarith
  have hsum : D * (∑ p ∈ P, count p n) ≤ P.card*n := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _p ∈ P, n := Finset.sum_le_sum (fun p hp => hN n (by dsimp [k] at hnk; omega) p hp)
      _ = _ := by simp
  let bad := (Finset.range n).filter (fun i => ¬ m.Coprime (a (i+1)))
  have hcard : bad.card ≤ ∑ p ∈ P, count p n := by
    let I := fun p => (Finset.range n).filter (fun i => p ∣ a (i+1))
    apply le_trans (Finset.card_le_card (t := P.biUnion I) ?_) (Finset.card_biUnion_le)
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
    obtain ⟨p, hp, hpm, hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hi2
    exact Finset.mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp,hpm,by omega⟩,
      Finset.mem_filter.mpr ⟨hi1,hpa⟩⟩
  by_contra! hf
  have obtain_hit : ∀ i : ℕ, ∃ j < w, ¬m.Coprime (a ((k+i)*w+j+1)) := by
    intro i
    apply hf
    calc
      L ≤ k*w := hL
      _ ≤ (k+i)*w := Nat.mul_le_mul_right w (by omega)
  choose hit hlt hbad using obtain_hit
  let f := fun i : ℕ => (k+i)*w + hit i
  have hmap : Set.MapsTo f (Finset.range k) bad := by
    intro i hi
    have hi' : i < k := Finset.mem_range.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hbad i⟩
    dsimp [f,n]
    have hle := Nat.mul_le_mul_right w (show k+i+1 ≤ 2*k by omega)
    rw [Nat.add_mul, Nat.one_mul] at hle
    exact lt_of_lt_of_le (Nat.add_lt_add_left (hlt i) _) hle
  have hinj : Function.Injective f := by
    intro i j he
    have div (x : ℕ) : f x / w = k+x := by
      dsimp [f]; rw [Nat.mul_comm (k+x), Nat.mul_add_div hw, Nat.div_eq_of_lt (hlt x), Nat.add_zero]
    have eq := congrArg (· / w) he
    simpa [div] using eq
  have hcount := Finset.card_le_card_of_injOn f hmap hinj.injOn
  rw [Finset.card_range] at hcount
  have hcontr := (Nat.mul_le_mul_left D (hcount.trans hcard)).trans hsum
  dsimp [D,n] at hcontr
  nlinarith [Nat.mul_pos hk hw]

theorem injective : Function.Injective a := by
  intro i j h
  by_cases hi : i = 0
  · subst i
    by_contra hne
    have hh := positive (n := j) (by omega)
    have hz : a 0 = 0 := rfl
    omega
  by_cases hj : j = 0
  · subst j
    have hh := positive (n := i) (by omega)
    have hz : a 0 = 0 := rfl
    omega
  exact injective_pos (by exact Nat.one_le_iff_ne_zero.mpr hi)
    (by exact Nat.one_le_iff_ne_zero.mpr hj) h

theorem of_sparse (h : ∀ p : ℕ, p.Prime → ∀ D : ℕ, ∃ N, ∀ n ≥ N, D * count p n ≤ n) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨fun n hn => positive hn, injective_pos, ?_⟩
  intro m hm
  change 1 ≤ m at hm
  by_contra hmissing
  have hmiss (s : ℕ) (hs : 0 < s) : a s ≠ m := fun he => hmissing ⟨s,hs,he⟩
  have ht : Tendsto a atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using injective.tendsto_cofinite
  obtain ⟨L, hL⟩ := tendsto_atTop_atTop.mp ht (m+1)
  obtain ⟨b, hb, hc⟩ := exists_stretch h hm (show 0 < Omega m+1 by omega) (L+3)
  let k := b + Omega m - 2
  have hsize : k+2 = b+Omega m := by dsimp [k]; omega
  have ha : Admissible (terms k) m := by
    refine ⟨hm, ?_, ?_⟩
    · intro hmem
      obtain ⟨s,hs,_,he⟩ := mem_terms.mp hmem
      exact hmiss s hs he
    · intro j hj hlen
      rw [get_previous k j (by rwa [terms_length] at hlen), hsize]
      have hrewrite : b + Omega m - j = b + (Omega m-1-j) + 1 := by omega
      rw [hrewrite]
      exact hc _ (by omega)
  have hle := next_le ha
  rw [← next_term] at hle
  have hlarge := hL (k+3) (by omega)
  omega

end
end Shannon


open Finset
namespace ShannonEstimates

def small (a : ℕ → ℕ) (B n : ℕ) : Finset ℕ :=
  (range n).filter fun i => (a (i+1)).divisors.card ≤ B

def multiples (a : ℕ → ℕ) (p n : ℕ) : Finset ℕ :=
  (range n).filter fun i => p ∣ a (i+1)

theorem sparse_multiples {a : ℕ → ℕ}
    (spacing : ∀ p s t, Nat.Prime p → 0<s → s<t → p∣a s → p∣a t →
      Omega (a t) < t-s)
    (rare : ∀ B D : ℕ, ∃ N, ∀ n ≥ N, D*(small a B n).card ≤ n)
    (p : ℕ) (hp : p.Prime) (D : ℕ) :
    ∃ N, ∀ n ≥ N, D*(multiples a p n).card ≤ n := by
  by_cases hD : D=0
  · subst D; simp
  let B := 4*D
  have hB : 0<B := by dsimp [B]; omega
  obtain ⟨N,hN⟩ := rare (2^B) (2*D)
  refine ⟨max N B, ?_⟩
  intro n hn
  have hBn : B≤n := (le_max_right ..).trans hn
  have hrare := hN n ((le_max_left ..).trans hn)
  let S := (multiples a p n).filter fun i => B < Omega (a (i+1))
  have hsep {i j : ℕ} (hi : i∈S) (hj : j∈S) (hlt : i<j) : B < j-i := by
    obtain ⟨hi,_⟩ := mem_filter.mp hi
    obtain ⟨hj,hlarge⟩ := mem_filter.mp hj
    have hh := spacing p (i+1) (j+1) hp (by omega) (by omega)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
    omega
  have hq {i j : ℕ} (hi : i∈S) (hj : j∈S) (he : i/B=j/B) : i=j := by
    have hm1 := Nat.mod_lt i hB
    have hm2 := Nat.mod_lt j hB
    have ha := Nat.mod_add_div i B
    have hb := Nat.mod_add_div j B
    rw [he] at ha
    rcases lt_trichotomy i j with h|h|h
    · have := hsep hi hj h; omega
    · exact h
    · have := hsep hj hi h; omega
  have hcount : S.card ≤ n/B+1 := by
    have hsub : S.image (fun i => i/B) ⊆ range (n/B+1) := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have hil : i<n := mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1
      exact mem_range.mpr (by have := Nat.div_le_div_right (c:=B) (Nat.le_of_lt hil); omega)
    have hc : (S.image (fun i => i/B)).card=S.card := card_image_of_injOn (fun _ hi _ hj he => hq hi hj he)
    simpa [hc] using card_le_card hsub
  have hpartition : multiples a p n ⊆ small a (2^B) n ∪ S := by
    intro i hi
    by_cases hh : B < Omega (a (i+1))
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,hh⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hi).1,(tau_le_power _).trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hh))⟩)
  have htotal := (card_le_card hpartition).trans (card_union_le (small a (2^B) n) S)
  have hmult := Nat.mul_le_mul_left B hcount
  rw [Nat.mul_add] at hmult
  have hdiv := Nat.mul_div_le n B
  have hbound : (2*D)*S.card ≤ n := by
    dsimp [B] at hBn hmult hdiv ⊢
    nlinarith [Nat.div_mul_le_self n (4*D)]
  have hscaled := Nat.mul_le_mul_left D htotal
  nlinarith
end ShannonEstimates


open Finset
namespace ShannonEstimates


noncomputable def values (n : ℕ) := (range n).image fun i => a (i+1)

theorem value_card (n : ℕ) : (values n).card=n := by
  simpa [values] using @Finset.card_image_of_injOn ℕ ℕ (range n) (fun i => a (i+1)) _ (by
    intro i _ j _ he
    have := Shannon.injective_pos (x₁:=i+1) (x₂:=j+1) (by simp) (by simp) he
    omega)

def restricted (B x : ℕ) := (Icc 1 x).filter fun t => t.divisors.card ≤ B

def eligible (L x : ℕ) (l : List ℕ) := (Icc 1 x).filter fun t =>
  t.divisors.card ≤ L ∧ ∀ y ∈ l, Nat.Coprime t y

def scale (B x : ℕ) := x * (Nat.log 2 (Nat.log 2 x))^B

theorem records (n : ℕ) (hn : 3 ≤ n) :
    ∃ x ≥ n, (∀ z ∈ values n, z ≤ x) ∧ ∀ L, ∃ l : List ℕ, l.length ≤ L ∧
      (∀ z ∈ l, 0 < z ∧ z ≤ x) ∧ eligible L x l ⊆ values n := by
  have hv : (values n).Nonempty := ⟨a (0+1),mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩⟩
  let x := (values n).max' hv
  have htop : ∀ z ∈ values n, z≤x := fun z h => le_max' _ _ h
  have hx : n ≤ x := by
    have hsub : values n ⊆ Icc 1 x := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_Icc.mpr ⟨Shannon.positive (by omega),htop _ hz⟩
    simpa [value_card,Nat.card_Icc] using card_le_card hsub
  refine ⟨x,hx,htop,?_⟩
  have mx : x∈values n := max'_mem _ _
  obtain ⟨i,hi,he⟩ := mem_image.mp mx
  have hi' := mem_range.mp hi
  have hi2 : 2 ≤ i := by
    by_contra! h
    interval_cases i <;> simp at he <;> omega
  obtain ⟨k,rfl⟩ : ∃ k, i=k+2 := ⟨i-2,by omega⟩
  change a (k+3)=x at he
  intro L
  let l := (terms k).take L
  have hprefix {z} (hz : z ∈ terms k) : z∈values n := by
    obtain ⟨s,hs,hs',rfl⟩ := Shannon.mem_terms.mp hz
    exact mem_image.mpr ⟨s-1,mem_range.mpr (by omega),by congr 1; omega⟩
  refine ⟨l,by simp [l],?_,?_⟩
  · intro z hz
    have hh := List.mem_of_mem_take hz
    exact ⟨Shannon.terms_pos _ z hh,htop _ (hprefix hh)⟩
  · intro z hz
    obtain ⟨hzx,hdiv,hcop⟩ := mem_filter.mp hz
    obtain ⟨hzpos,hzle⟩ := mem_Icc.mp hzx
    by_cases used : z∈terms k
    · exact hprefix used
    have had : Shannon.Admissible (terms k) z := by
      refine ⟨hzpos,used,?_⟩
      intro j hj hlen
      apply hcop
      have hjl : j < l.length := by
        have how : Omega z ≤ z.divisors.card := omega_le_tau z
        simp [l]; omega
      simpa [l,List.getElem?_eq_getElem hlen,List.getD] using (List.getElem_mem (l:=l) hjl)
    have hsmall := Shannon.next_le had
    rw [← Shannon.next_term,he] at hsmall
    exact (Nat.le_antisymm hzle hsmall) ▸ mx

theorem rare_of_counts
    (upper : ∀ B, ∃ C X : ℕ, ∀ x ≥ X, (restricted B x).card * Nat.log 2 x ≤ C*scale B x)
    (lower : ∀ B E, ∃ L X : ℕ, ∀ x ≥ X, ∀ l : List ℕ, l.length ≤ L →
      (∀ z∈l, 0<z ∧ z≤x) → E*scale B x ≤ (eligible L x l).card * Nat.log 2 x)
    (B D : ℕ) : ∃ N, ∀ n ≥ N, D*(small a B n).card ≤ n := by
  obtain ⟨C,U,hu⟩ := upper B
  obtain ⟨L,V,hl⟩ := lower B (D*C)
  refine ⟨max 3 (max U V),?_⟩
  intro n hn
  have hn3 : 3≤n := (le_max_left ..).trans hn
  obtain ⟨x,hx,htop,hr⟩ := records n hn3
  obtain ⟨l,hlL,hlx,inc⟩ := hr L
  have hU := hu x (by omega)
  have hV := hl x (by omega) l hlL hlx
  have hN : (eligible L x l).card ≤ n := by simpa [value_card] using card_le_card inc
  have hbad : (small a B n).card ≤ (restricted B x).card := by
    apply card_le_card_of_injOn (fun i => a (i+1))
    · intro i hi
      obtain ⟨hi,hb⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Shannon.positive (by omega),htop _ (mem_image.mpr ⟨i,hi,rfl⟩)⟩,hb⟩
    · intro i hi j hj he
      have := Shannon.injective_pos (x₁:=i+1) (x₂:=j+1) (by simp) (by simp) he
      omega
  have logpos : 0<Nat.log 2 x := Nat.log_pos (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_right _ logpos
  calc
    D*(small a B n).card*Nat.log 2 x ≤ D*((restricted B x).card*Nat.log 2 x) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbad)
    _ ≤ D*(C*scale B x) := Nat.mul_le_mul_left _ hU
    _ = D*C*scale B x := (Nat.mul_assoc ..).symm
    _ ≤ _ := hV.trans (Nat.mul_le_mul_right _ hN)
end ShannonEstimates


open Finset
namespace ShannonEstimates

def rough (L x : ℕ) := (Icc 1 x).filter fun t =>
  t.divisors.card ≤ L ∧ ∀ p ∈ t.primeFactors, (Nat.log 2 x)^2 < p

theorem prime_card_le_log {t : ℕ} (ht : 0<t) :
    t.primeFactors.card ≤ Nat.log 2 t := by
  apply Nat.le_log_of_pow_le (by decide)
  calc
    2 ^ t.primeFactors.card = ∏ _p ∈ t.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ t.primeFactors, p := prod_le_prod' (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
    _ ≤ t := Nat.le_of_dvd ht (Nat.prod_primeFactors_dvd t)

theorem delete_bound {L x : ℕ} (hx : 4 ≤ x) {l : List ℕ} (hlen : l.length ≤ L)
    (hw : ∀ z ∈ l, 0<z ∧ z≤x) :
    (rough L x).card * Nat.log 2 x ≤ (eligible L x l).card * Nat.log 2 x + L*x := by
  let h := Nat.log 2 x
  have hh : 0<h := Nat.log_pos (by decide) (by omega)
  let allp := l.toFinset.biUnion Nat.primeFactors
  let large := allp.filter fun p => h^2<p
  let kills := fun p : ℕ => (Icc 1 x).filter fun t => p∣t
  have hall : allp.card ≤ L*h := by
    calc
      allp.card ≤ l.toFinset.card*h := card_biUnion_le_card_mul _ _ _ (by
        intro z hz
        have ⟨h1,h2⟩ := hw z (List.mem_toFinset.mp hz)
        exact (prime_card_le_log h1).trans (Nat.log_mono_right h2))
      _ ≤ L*h := Nat.mul_le_mul_right _ (l.toFinset_card_le.trans hlen)
  have hlarg : large.card ≤ L*h := (card_le_card (filter_subset _ _)).trans hall
  have hkill : (large.biUnion kills).card ≤ (L*h)*(x/(h^2)) := by
    refine (card_biUnion_le_card_mul _ _ (x/h^2) ?_).trans (Nat.mul_le_mul_right _ hlarg)
    intro p hp
    have hlt := (mem_filter.mp hp).2
    have eq : (kills p).card = x/p := by
      rw [← Nat.card_multiples' x p]
      congr 1
      ext i
      simp [kills]
      omega
    rw [eq]
    exact Nat.div_le_div_left (Nat.le_of_lt hlt) (by positivity)
  have inc : rough L x ⊆ eligible L x l ∪ large.biUnion kills := by
    intro t ht
    obtain ⟨hx',hdiv,hr⟩ := mem_filter.mp ht
    by_cases good : ∀ z ∈ l, Nat.Coprime t z
    · exact mem_union_left _ (mem_filter.mpr ⟨hx',hdiv,good⟩)
    · push Not at good
      obtain ⟨z,hz,hbad⟩ := good
      obtain ⟨p,hp,hpt,hpz⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
      have htp : p∈t.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpt,by obtain ⟨_,_⟩ := mem_Icc.mp hx'; omega⟩
      have hzp : p∈z.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpz,(hw z hz).1.ne'⟩
      apply mem_union_right
      apply mem_biUnion.mpr
      exact ⟨p,mem_filter.mpr ⟨mem_biUnion.mpr ⟨z,List.mem_toFinset.mpr hz,hzp⟩,hr p htp⟩,mem_filter.mpr ⟨hx',hpt⟩⟩
  have hc := (card_le_card inc).trans (card_union_le _ _)
  calc
    (rough L x).card * h ≤ ((eligible L x l).card + (large.biUnion kills).card)*h := Nat.mul_le_mul_right _ hc
    _ ≤ (eligible L x l).card*h + (L*h)*(x/h^2)*h := by
      rw [Nat.add_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hkill) _
    _ = (eligible L x l).card*h + L*((x/h^2)*h^2) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.div_mul_le_self x (h^2))) _

theorem uniform_from_rough
    (abundance : ∀ B E : ℕ, ∃ X, ∀ x ≥ X,
      E*scale B x ≤ (rough (2^(B+2)) x).card * Nat.log 2 x)
    (B E : ℕ) : ∃ L X : ℕ, ∀ x ≥ X, ∀ l : List ℕ, l.length ≤ L →
      (∀ z ∈ l, 0<z ∧ z≤x) → E*scale B x ≤ (eligible L x l).card * Nat.log 2 x := by
  let L := 2^(B+2)
  obtain ⟨X,hX⟩ := abundance B (E+L)
  refine ⟨L,max X 4,?_⟩
  intro x hx l hl hw
  have hx4 : 4 ≤ x := (le_max_right ..).trans hx
  have h1 := hX x ((le_max_left ..).trans hx)
  have h2 := delete_bound hx4 hl hw
  have hbase : 2≤Nat.log 2 x := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hh := Nat.log_pos (b:=2) (by decide) hbase
  have hxscale : x ≤ scale B x := by
    dsimp [scale]; simpa using Nat.mul_le_mul_left x (show 1≤(Nat.log 2 (Nat.log 2 x))^B from Nat.one_le_pow _ _ hh)
  change (E+L)*scale B x ≤ (rough L x).card * Nat.log 2 x at h1
  have h3 := Nat.mul_le_mul_left L hxscale
  rw [Nat.add_mul] at h1
  omega
end ShannonEstimates


open Finset
namespace ShannonEstimates

def roughAt (K y x : ℕ) := (Icc 1 x).filter fun n =>
  n.divisors.card ≤ K ∧ ∀ p ∈ n.primeFactors, y<p

theorem prime_step {P : Finset ℕ} {K y x : ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ y<p) :
    ∑ p ∈ P, (roughAt K y (x/p)).card ≤ (roughAt (2*K) y x).card * (2*K) := by
  let A := P.sigma fun p => roughAt K y (x/p)
  let R := roughAt (2*K) y x
  let T := R.sigma Nat.divisors
  let f := fun (v : (p : ℕ) × ℕ) => (⟨v.1*v.2,v.1⟩ : (t : ℕ) × ℕ)
  have hf : Set.MapsTo f (A : Set _) (T : Set _) := by
    rintro ⟨p,m⟩ h
    obtain ⟨hp,hm⟩ := mem_sigma.mp h
    obtain ⟨prime,py⟩ := hP p hp
    obtain ⟨hi,hc,hy⟩ := mem_filter.mp hm
    obtain ⟨hmpos,hmx⟩ := mem_Icc.mp hi
    have pmpos := Nat.mul_pos prime.pos hmpos
    apply mem_sigma.mpr
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨pmpos,?_⟩,?_,?_⟩, Nat.mem_divisors.mpr ⟨Nat.dvd_mul_right p m,pmpos.ne'⟩⟩
    · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le prime.pos).mp hmx
    · exact (prime_mul_divisors prime hmpos).trans (Nat.mul_le_mul_left _ hc)
    · intro q hq
      change q ∈ (p*m).primeFactors at hq
      rw [Nat.primeFactors_mul prime.ne_zero (Nat.ne_of_gt (show 0 < m from hmpos)),prime.primeFactors] at hq
      rcases mem_union.mp hq with h1|h2
      · exact (mem_singleton.mp h1) ▸ py
      · exact hy q h2
  have hinj : Set.InjOn f (A : Set _) := by
    rintro ⟨p,m⟩ hpm ⟨q,s⟩ hqs he
    have hpq : p=q := congrArg Sigma.snd he
    have heq : p*m=q*s := congrArg Sigma.fst he
    subst q
    have hp := (hP p (mem_sigma.mp hpm).1).1.pos
    have hm : m=s := Nat.eq_of_mul_eq_mul_left hp heq
    subst s
    rfl
  have hcard := card_le_card_of_injOn f hf hinj
  change A.card ≤ T.card at hcard
  calc
    _ = A.card := (card_sigma ..).symm
    _ ≤ T.card := hcard
    _ = ∑ t ∈ R, t.divisors.card := card_sigma ..
    _ ≤ _ := by
      simpa [R] using (sum_le_card_nsmul R (fun t => t.divisors.card) (2*K)
        (fun t ht => (mem_filter.mp ht).2.1))
end ShannonEstimates


open Finset
namespace ShannonEstimates
abbrev lg (x : ℕ) := Nat.log 2 x
abbrev ll (x : ℕ) := lg (lg x)
abbrev primesIn (c x : ℕ) := (Nat.sqrt x).primesLE.filter fun p => (lg x)^c<p

theorem lower_induction
    (base : ∀ c : ℕ, ∃ C : ℕ, 0<C ∧ ∃ X, ∀ x≥X,
      x ≤ C * (roughAt 2 ((lg x)^c) x).card * lg x)
    (logs : ∀ c : ℕ, ∃ X, ∀ x≥X, ∀ p : ℕ, 0<p → p≤x.sqrt →
      (lg x)^c ≤ (lg (x/p))^(c+1) ∧ ll x ≤ 2*ll (x/p))
    (supply : ∀ c : ℕ, ∃ A : ℕ, 0<A ∧ ∃ X, ∀ x≥X,
      x * ll x ≤ A * ∑ p ∈ primesIn c x, x/p)
    (k c : ℕ) : ∃ C : ℕ, 0<C ∧ ∃ X, ∀ x≥X,
      x*(ll x)^k ≤ C * (roughAt (2^(k+1)) ((lg x)^c) x).card * lg x := by
  induction k generalizing c with
  | zero => simpa using base c
  | succ k ih =>
    obtain ⟨C,hC,X,hX⟩ := ih (c+1)
    obtain ⟨A,hA,U,hU⟩ := supply c
    obtain ⟨V,hV⟩ := logs c
    let K := 2^(k+1)
    let M := 2^k*C
    refine ⟨A*M*(2*K),by dsimp [M,K]; positivity,max (X*X) (max U V),?_⟩
    intro x hx
    have hroot : X ≤ x.sqrt := Nat.le_sqrt.mpr (by omega)
    let P := primesIn c x
    let R := roughAt (2*K) ((lg x)^c) x
    have spec {p : ℕ} (hp : p ∈ P) : p.Prime ∧ p ≤ x.sqrt ∧ (lg x)^c < p := by
      obtain ⟨hv,ht⟩ := mem_filter.mp hp
      obtain ⟨hp',pr⟩ := Nat.mem_primesLE.mp hv
      exact ⟨pr,hp',ht⟩
    have term {p : ℕ} (hp : p∈P) :
        (x/p)*(ll x)^k ≤ M*(roughAt K ((lg x)^c) (x/p)).card*lg x := by
      obtain ⟨pr,hps,_⟩ := spec hp
      have hsp : x.sqrt ≤ x/p := (Nat.le_div_iff_mul_le pr.pos).mpr
        ((Nat.mul_le_mul_left _ hps).trans (Nat.sqrt_le x))
      have hprev := hX (x/p) (hroot.trans hsp)
      obtain ⟨hcut,hll⟩ := hV x (by omega) p pr.pos hps
      have hc : (roughAt K ((lg (x/p))^(c+1)) (x/p)).card ≤
          (roughAt K ((lg x)^c) (x/p)).card := by
        apply card_le_card
        intro t ht
        obtain ⟨ht',htd,htr⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨ht',htd,fun q hq => hcut.trans_lt (htr q hq)⟩
      have hlog := Nat.log_mono_right (b:=2) (Nat.div_le_self x p)
      change (x/p)*(ll (x/p))^k ≤ C * (roughAt K _ (x/p)).card * lg (x/p) at hprev
      calc
        _ ≤ (x/p)*(2*ll (x/p))^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hll k)
        _ = 2^k*((x/p)*(ll (x/p))^k) := by ring
        _ ≤ 2^k*(C*(roughAt K _ (x/p)).card*lg (x/p)) := Nat.mul_le_mul_left _ hprev
        _ ≤ 2^k*(C*(roughAt K ((lg x)^c) (x/p)).card*lg x) := by gcongr
        _ = _ := by dsimp [M]; ring
    have hall : (∑ p ∈ P, x/p)*(ll x)^k ≤ M*(∑ p ∈ P,(roughAt K ((lg x)^c) (x/p)).card)*lg x := by
      simpa only [sum_mul, mul_sum] using (sum_le_sum fun p hp => term hp)
    have hstep := prime_step (K:=K) (x:=x) (y:=(lg x)^c) (P:=P)
      (fun p hp => ⟨(spec hp).1,(spec hp).2.2⟩)
    have hsup := hU x (by omega)
    change x*ll x ≤ A*(∑ p ∈ P,x/p) at hsup
    have recpow : 2^(k+1+1)=2*K := by simp [K,pow_succ,Nat.mul_comm]
    rw [recpow]
    calc
      x*(ll x)^(k+1) = (x*ll x)*(ll x)^k := by ring
      _ ≤ (A*(∑ p ∈ P,x/p))*(ll x)^k := Nat.mul_le_mul_right _ hsup
      _ = A*((∑ p ∈ P,x/p)*(ll x)^k) := by ring
      _ ≤ A*(M*(∑ p ∈ P,(roughAt K ((lg x)^c) (x/p)).card)*lg x) := Nat.mul_le_mul_left A hall
      _ ≤ A*(M*(R.card*(2*K))*lg x) := by gcongr
      _ = _ := by dsimp [R]; ring

theorem finish_lower
    (h : ∀ k c : ℕ, ∃ C : ℕ, 0<C ∧ ∃ X, ∀ x≥X,
      x*(ll x)^k ≤ C * (roughAt (2^(k+1)) ((lg x)^c) x).card * lg x)
    (B E : ℕ) : ∃ X, ∀ x ≥ X, E*scale B x ≤ (rough (2^(B+2)) x).card*lg x := by
  obtain ⟨C,hC,X,hX⟩ := h (B+1) 2
  refine ⟨max X (2^(2^(C*E))),?_⟩
  intro x hx
  have hh := hX x ((le_max_left ..).trans hx)
  have hlarge : C*E ≤ ll x := Nat.le_log_of_pow_le (by decide)
    (Nat.le_log_of_pow_le (by decide) ((le_max_right ..).trans hx))
  change x*(ll x)^(B+1) ≤ C * (rough (2^(B+2)) x).card * lg x at hh
  change E * (x*(ll x)^B) ≤ _
  apply Nat.le_of_mul_le_mul_left _ hC
  calc
    C*(E*(x*(ll x)^B)) = (x*(ll x)^B)*(C*E) := by ring
    _ ≤ (x*(ll x)^B)*ll x := Nat.mul_le_mul_left _ hlarge
    _ = x*(ll x)^(B+1) := by ring
    _ ≤ _ := by simpa [Nat.mul_assoc] using hh
end ShannonEstimates


/-!
# Fixed divisor-count upper bound for Shannon's permutation conjecture

The fixed-order almost-prime counting estimates go back to Landau and
Hardy–Ramanujan, *The normal number of prime factors of a number n* (1917).
This weaker quantitative bound is the H1 needed for Scott R. Shannon's A356903.
The proof uses the Chebyshev theta bound and the harmonic-number estimate in mathlib.
Its dyadic decomposition, prime-factor encoding and largest-prime count are given below.
-/

namespace ShannonUpper
open Finset
noncomputable section

def primeHarm (x : ℕ) : ℝ := ∑ p ∈ x.primesLE, (p : ℝ)⁻¹

theorem real_log_upper (n : ℕ) : Real.log n ≤ ((Nat.log 2 n : ℝ)+1)*Real.log 2 := by
  by_cases hn : n = 0
  · subst n; simp; positivity
  have h : (n : ℝ) ≤ (2:ℝ)^(Nat.log 2 n+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (b:=2) (by decide) n).le
  have H := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) h
  rw [Real.log_pow] at H
  push_cast at H
  exact H

theorem nat_log_lower {n : ℕ} (hn : 0 < n) : (Nat.log 2 n : ℝ)*Real.log 2 ≤ Real.log n := by
  have h : (2:ℝ)^Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  simpa only [Real.log_pow] using Real.log_le_log (show (0:ℝ)<2^Nat.log 2 n by positivity) h

private theorem dyadic (x i : ℕ) :
    ∑ p ∈ x.primesLE.filter (fun p => Nat.log 2 p - 1 = i), (p : ℝ)⁻¹ ≤ 4/((i:ℝ)+1) := by
  let F := x.primesLE.filter (fun p => Nat.log 2 p - 1 = i)
  let d : ℝ := (2:ℝ)^(i+1) * ((i:ℝ)+1) * Real.log 2
  have hd : 0 < d := by dsimp [d]; positivity
  have bounds {p : ℕ} (hp : p ∈ F) :
      2^(i+1) ≤ p ∧ p ≤ 2^(i+2) ∧ (i+1:ℝ)*Real.log 2 ≤ Real.log p := by
    obtain ⟨hp1,hi⟩ := mem_filter.mp hp
    have hp2 := (Nat.mem_primesLE.mp hp1).2.two_le
    have he := Nat.log_pos (b := 2) (by decide) hp2
    have hid : Nat.log 2 p = i+1 := by omega
    have h1 := Nat.pow_log_le_self 2 (x:=p) (by omega)
    have h2 := Nat.lt_pow_succ_log_self (b:=2) (by decide) p
    have h3 := nat_log_lower (n:=p) (by omega)
    rw [hid] at h1 h2 h3
    exact ⟨h1,h2.le,by exact_mod_cast h3⟩
  have weighted : (∑ p ∈ F, (p:ℝ)⁻¹)*d ≤ ∑ p ∈ F, Real.log p := by
    rw [sum_mul]
    apply sum_le_sum
    intro p hp
    have ⟨ha,_,hc⟩ := bounds hp
    have hge : (2:ℝ)^(i+1) ≤ p := by exact_mod_cast ha
    have hpos : (0:ℝ) < p := lt_of_lt_of_le (by positivity : (0:ℝ)<2^(i+1)) hge
    rw [inv_mul_eq_div, div_le_iff₀ hpos]
    dsimp [d]
    calc
      _ = (2:ℝ)^(i+1) * (((i:ℝ)+1)* Real.log 2) := by ring
      _ ≤ p * Real.log p := mul_le_mul hge hc (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  have big : ∑ p ∈ F, Real.log p ≤ Real.log 4 * (2:ℝ)^(i+2) := by
    calc
      _ ≤ ∑ p ∈ (2^(i+2)).primesLE, Real.log (p : ℕ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          exact Nat.mem_primesLE.mpr ⟨(bounds hp).2.1,(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2⟩
        · intro p hp _
          exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
      _ ≤ _ := by rw [← Chebyshev.theta_eq_sum_primesLE_log]; push_cast; exact Chebyshev.theta_le_log4_mul_x (by positivity)
  change (∑ p ∈ F, (p:ℝ)⁻¹) ≤ _
  apply (mul_le_mul_iff_of_pos_right hd).mp
  apply (weighted.trans big).trans
  have hl : Real.log 4 = 2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]; norm_num
  dsimp [d]
  rw [hl, pow_succ (2:ℝ) (i+1)]
  field_simp
  ring_nf
  norm_num

theorem primeHarm_le (x : ℕ) :
    primeHarm x ≤ 4*(1+Real.log (Nat.log 2 x)) := by
  let f := fun p => Nat.log 2 p - 1
  have hmap : ∀ p ∈ x.primesLE, f p ∈ range (Nat.log 2 x) := by
    intro p hp
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
    have hp' := Nat.log_pos (b:=2) (by decide) hp.two_le
    have hle' := Nat.log_mono_right (b:=2) hle
    simp only [f,mem_range]; omega
  unfold primeHarm
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ i ∈ range (Nat.log 2 x), 4/((i:ℝ)+1) := sum_le_sum (fun i _ => dyadic x i)
    _ = 4*(harmonic (Nat.log 2 x) : ℝ) := by
      simp [harmonic, mul_sum, div_eq_mul_inv]
    _ ≤ _ := by gcongr; exact harmonic_le_one_add_log _
end
end ShannonUpper


namespace ShannonUpper
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega
noncomputable section

def low (B x : ℕ) := (Icc 1 x).filter fun t => t.divisors.card ≤ B

theorem sum_le_by_injection {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    (g : α → β) (f : β → ℝ) (hmap : ∀ i ∈ s, g i ∈ t) (hinj : Set.InjOn g s)
    (hn : ∀ b ∈ t, 0 ≤ f b) :
    ∑ i ∈ s, f (g i) ≤ ∑ j ∈ t, f j := by
  rw [← sum_image hinj]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmap) (fun b hb _ => hn b hb)

theorem harmonic_low (B x : ℕ) :
    ∑ d ∈ low B x, (d : ℝ)⁻¹ ≤ (1 + primeHarm x)^B := by
  classical
  let P := insert 1 x.primesLE
  let W := Fintype.piFinset fun _ : Fin B => P
  have rep (n : ℕ) (hn : n ∈ low B x) :
      ∃ f ∈ W, ∏ i, f i = n := by
    obtain ⟨hz,ht⟩ := mem_filter.mp hn
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp hz
    let a := n.primeFactorsList ++ List.replicate (B-n.primeFactorsList.length) 1
    have hl : n.primeFactorsList.length ≤ B := (omega_le_tau n).trans ht
    have ha : a.length = B := by simp [a]; omega
    let f : Fin B → ℕ := fun i => a.get (Fin.cast ha.symm i)
    refine ⟨f, Fintype.mem_piFinset.mpr (fun i => ?_), ?_⟩
    · have hm := a.get_mem (Fin.cast ha.symm i)
      rcases List.mem_append.mp hm with h | h
      · obtain ⟨hp,hd⟩ := (Nat.mem_primeFactorsList (by omega)).mp h
        exact mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn1 hd).trans hn2,hp⟩)
      · exact mem_insert.mpr (Or.inl (List.mem_replicate.mp h).2)
    · have fac : List.ofFn f = a := by
        apply List.ext_getElem (by simp [ha])
        intro i hi1 hi2
        simp [f]
      rw [← List.prod_ofFn, fac, List.prod_append, Nat.prod_primeFactorsList (by omega)]
      simp
  let F (n : ℕ) : Fin B → ℕ := if h : n ∈ low B x then (rep n h).choose else fun _ => 1
  have spec (n) (hn : n ∈ low B x) : F n ∈ W ∧ ∏ i, F n i = n := by
    simpa [F,hn] using (rep n hn).choose_spec
  let weight := fun f : Fin B → ℕ => ∏ i, ((f i : ℝ)⁻¹)
  calc
    _ = ∑ n ∈ low B x, weight (F n) := by
      apply sum_congr rfl
      intro n hn
      dsimp [weight]
      rw [Finset.prod_inv_distrib, ← Nat.cast_prod, (spec n hn).2]
    _ ≤ ∑ f ∈ W, weight f := by
      apply sum_le_by_injection F weight (fun i hi => (spec i hi).1)
      · intro i hi j hj he
        exact (spec i hi).2.symm.trans ((congrArg (fun u : Fin B → ℕ => ∏ k, u k) he).trans (spec j hj).2)
      · intro f _; dsimp [weight]; positivity
    _ = (∑ p ∈ P, (p:ℝ)⁻¹)^B := (Finset.sum_pow' P (fun p : ℕ => (p:ℝ)⁻¹) B).symm
    _ = _ := by
      have h1 : 1 ∉ x.primesLE := fun h => Nat.not_prime_one (Nat.mem_primesLE.mp h).2
      simp [P, primeHarm, sum_insert h1]

end
end ShannonUpper


namespace ShannonUpper
open Finset ArithmeticFunction
noncomputable section

/-- Remove one occurrence of the largest prime factor and sum its logarithm by cofactor. -/
theorem weighted_low (B x : ℕ) (S : Finset ℕ)
    (hs : ∀ t ∈ S, 1 < t ∧ t ∈ low B x) :
    ∑ t ∈ S, Real.log (t:ℝ) ≤ (B:ℝ) * (Real.log 4 * x) * (1+primeHarm x)^B := by
  classical
  let q (t : ℕ) := if h : t.primeFactors.Nonempty then t.primeFactors.max' h else 1
  let d (t : ℕ) := t / q t
  have q_mem {t} (ht : t ∈ S) : q t ∈ t.primeFactors := by
    have hn := Nat.nonempty_primeFactors.mpr (hs t ht).1
    simpa only [q,dif_pos hn] using t.primeFactors.max'_mem hn
  have eqn {t} (ht : t ∈ S) : d t * q t = t := Nat.div_mul_cancel (Nat.mem_primeFactors.mp (q_mem ht)).2.1
  have d_mem {t} (ht : t ∈ S) : d t ∈ low B x := by
    have ⟨ht1,ht2⟩ := hs t ht
    obtain ⟨hI,hcard⟩ := mem_filter.mp ht2
    have fd : d t ∣ t := Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp (q_mem ht)).2.1
    have hd : 0 < d t := by
      by_contra! hh
      have he := eqn ht
      rw [Nat.eq_zero_of_le_zero hh] at he
      simp at he; omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,(Nat.le_of_dvd (by omega) fd).trans (mem_Icc.mp hI).2⟩,
      (card_le_card (Nat.divisors_subset_of_dvd (by omega) fd)).trans hcard⟩
  have weight {t} (ht : t ∈ S) : Real.log t ≤ (B:ℝ)*Real.log (q t) := by
    have ⟨ht1,ht2⟩ := hs t ht
    have hn := Nat.nonempty_primeFactors.mpr ht1
    have hc : t.primeFactorsList.length ≤ B := (omega_le_tau t).trans (mem_filter.mp ht2).2
    have hprod := List.prod_le_pow_card t.primeFactorsList (q t) (by
      intro p hp
      have hh := (Nat.mem_primeFactorsList (by omega)).mp hp
      have hm := Nat.mem_primeFactors.mpr ⟨hh.1,hh.2,by omega⟩
      simpa only [q,dif_pos hn] using t.primeFactors.le_max' p hm)
    rw [Nat.prod_primeFactorsList (by omega)] at hprod
    have hp := (Nat.mem_primeFactors.mp (q_mem ht)).1
    have hpow := hprod.trans (Nat.pow_le_pow_right hp.pos hc)
    have H := Real.log_le_log (show 0 < (t:ℝ) by exact_mod_cast (show 0<t by omega))
      (show (t:ℝ) ≤ (q t : ℝ)^B by exact_mod_cast hpow)
    simpa [Real.log_pow] using H
  have fiber (v : ℕ) (hv : v ∈ low B x) :
      ∑ t ∈ S.filter (fun t => d t = v), Real.log (q t : ℝ) ≤ (Real.log 4*x)*(v:ℝ)⁻¹ := by
    have hvpos : 0 < v := (mem_Icc.mp (mem_filter.mp hv).1).1
    calc
      _ ≤ ∑ p ∈ (x/v).primesLE, Real.log (p:ℕ) := by
        apply sum_le_by_injection q (fun p : ℕ => Real.log p)
        · intro t ht
          obtain ⟨ht,hv⟩ := mem_filter.mp ht
          have hn := (mem_Icc.mp (mem_filter.mp (hs t ht).2).1).2
          have he := eqn ht
          rw [hv] at he
          exact Nat.mem_primesLE.mpr ⟨(Nat.le_div_iff_mul_le hvpos).mpr (by rw [Nat.mul_comm,he]; exact hn),
            (Nat.mem_primeFactors.mp (q_mem ht)).1⟩
        · intro i hi j hj he
          obtain ⟨hi, hdi⟩ := mem_filter.mp hi
          obtain ⟨hj, hdj⟩ := mem_filter.mp hj
          calc
            i = _ := (eqn hi).symm
            _ = j := by rw [he,hdi,← hdj,eqn hj]
        · intro p _; exact Real.log_natCast_nonneg p
      _ ≤ Real.log 4 * ((x/v:ℕ):ℝ) := by
        rw [← Chebyshev.theta_eq_sum_primesLE_log]
        exact Chebyshev.theta_le_log4_mul_x (by positivity)
      _ ≤ Real.log 4 * ((x:ℝ)/v) := by gcongr; exact Nat.cast_div_le
      _ = _ := by rw [div_eq_mul_inv]; ring
  calc
    _ ≤ ∑ t ∈ S, (B:ℝ)*Real.log (q t : ℝ) := sum_le_sum (fun t ht => weight ht)
    _ = (B:ℝ) * (∑ v ∈ low B x, ∑ t ∈ S.filter (fun t => d t = v), Real.log (q t : ℝ)) := by
      rw [← mul_sum, sum_fiberwise_of_maps_to (fun t ht => d_mem ht)]
    _ ≤ (B:ℝ) * (∑ v ∈ low B x, (Real.log 4*x)*(v:ℝ)⁻¹) := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fiber) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (harmonic_low B x) (by positivity)
end
end ShannonUpper


namespace ShannonUpper
open Finset
noncomputable section

theorem total_log (B x : ℕ) (hx : 4 ≤ x) :
    ((low B x).card : ℝ)*Real.log x ≤
      2*x + 2*((B:ℝ)*(Real.log 4*x)*(1+primeHarm x)^B) := by
  let small := (low B x).filter fun t => t ≤ x.sqrt
  let large := (low B x).filter fun t => ¬ t ≤ x.sqrt
  have hcard : small.card + large.card = (low B x).card := card_filter_add_card_filter_not _
  have hsmall : small.card ≤ x.sqrt := by
    calc
      _ ≤ (Icc 1 x.sqrt).card := card_le_card (fun t ht =>
        mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp ht).1).1).1,(mem_filter.mp ht).2⟩)
      _ = _ := by simp
  have hsqrt : (x.sqrt:ℝ) ≤ Real.sqrt x := by
    have h := Nat.sqrt_le x
    have hh : (x.sqrt:ℝ)*(x.sqrt:ℝ) ≤ x := by exact_mod_cast h
    nlinarith [Real.sq_sqrt (show 0≤(x:ℝ) by positivity), Real.sqrt_nonneg (x:ℝ)]
  have hreal : Real.log x ≤ 2 * Real.sqrt x := by
    have h := Real.log_le_rpow_div (show 0≤(x:ℝ) by positivity) (show (0:ℝ)<1/2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at h
    linarith
  have part : (small.card:ℝ)*Real.log x ≤ 2*x := by
    calc
      _ ≤ Real.sqrt x * (2*Real.sqrt x) := mul_le_mul
        ((show (small.card:ℝ)≤x.sqrt by exact_mod_cast hsmall).trans hsqrt) hreal
        (Real.log_natCast_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by nlinarith [Real.sq_sqrt (show 0≤(x:ℝ) by positivity)]
  have hs (t) (ht : t ∈ large) : 1<t ∧ t ∈ low B x := by
    obtain ⟨hm,hl⟩ := mem_filter.mp ht
    have hh := Nat.sqrt_pos.mpr (show 0<x by omega)
    exact ⟨by omega,hm⟩
  have hlarge : (large.card:ℝ)*Real.log x ≤ 2* ∑ t ∈ large, Real.log (t:ℝ) := by
    rw [mul_sum]
    calc
      _ = ∑ _t ∈ large, Real.log (x:ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro t ht
        have hh := Nat.sqrt_lt.mp (lt_of_not_ge (mem_filter.mp ht).2)
        have hh' : (x:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast (show x≤t^2 by nlinarith)
        have H := Real.log_le_log (show (0:ℝ)<x by exact_mod_cast (show 0<x by omega)) hh'
        simpa [Real.log_pow] using H
  rw [← hcard, Nat.cast_add, add_mul]
  exact add_le_add part (hlarge.trans (mul_le_mul_of_nonneg_left (weighted_low B x large hs) (by norm_num)))

theorem H1 : ∀ B : ℕ, ∃ C X : ℕ, ∀ x ≥ X,
    ((Finset.Icc 1 x).filter (fun t : ℕ => t.divisors.card ≤ B)).card * Nat.log 2 x ≤
      C * (x * (Nat.log 2 (Nat.log 2 x)) ^ B) := by
  intro B
  refine ⟨4+8*B*13^B, 4, ?_⟩
  intro x hx
  let J := Nat.log 2 (Nat.log 2 x)
  have hJp : 1 ≤ J := Nat.log_pos (by decide) (Nat.le_log_of_pow_le (by decide) (by simpa using hx))
  have hJ : (1:ℝ) ≤ J := by exact_mod_cast hJp
  have hl2 := Real.log_two_lt_d9
  have hg2 := Real.log_two_gt_d9
  have H := real_log_upper (Nat.log 2 x)
  change Real.log (Nat.log 2 x) ≤ ((J:ℝ)+1)*Real.log 2 at H
  have hprim : 1+primeHarm x ≤ 13*(J:ℝ) := by
    have := primeHarm_le x
    nlinarith [mul_nonneg (show 0≤(J:ℝ) by positivity) (show 0≤1-Real.log 2 by linarith)]
  have hnon : 0 ≤ primeHarm x := by unfold primeHarm; positivity
  have hpow := pow_le_pow_left₀ (show 0≤1+primeHarm x by linarith) hprim B
  have hfour : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num; linarith
  have lowlog : (Nat.log 2 x : ℝ) ≤ 2*Real.log x := by
    have h2 := nat_log_lower (n:=x) (by omega)
    nlinarith [mul_nonneg (show 0≤(Nat.log 2 x:ℝ) by positivity) (show 0≤Real.log 2-1/2 by linarith)]
  have jpow := one_le_pow₀ hJ (n:=B)
  have realbound : ((low B x).card:ℝ)*(Nat.log 2 x:ℝ) ≤
      (4+8*(B:ℝ)*13^B)*((x:ℝ)*(J:ℝ)^B) := by
    calc
      _ ≤ 2*(((low B x).card:ℝ)*Real.log x) := by
        calc
          _ ≤ ((low B x).card:ℝ)*(2*Real.log x) := mul_le_mul_of_nonneg_left lowlog (by positivity)
          _ = _ := by ring
      _ ≤ 2*(2*x+2*((B:ℝ)*(Real.log 4*x)*(1+primeHarm x)^B)) := by
        exact mul_le_mul_of_nonneg_left (total_log B x hx) (by norm_num)
      _ ≤ 2*(2*x+2*((B:ℝ)*(2*x)*(13*(J:ℝ))^B)) := by gcongr
      _ ≤ _ := by
        rw [mul_pow]
        nlinarith [mul_nonneg (show 0≤(x:ℝ) by positivity) (sub_nonneg.mpr jpow)]
  change (low B x).card * Nat.log 2 x ≤ _ * (x * J^B)
  exact_mod_cast realbound
end
end ShannonUpper


namespace ShannonSupply
open Finset
noncomputable section
theorem harmonic_le_product (n : ℕ) :
    (harmonic n : ℝ) ≤ ∏ p ∈ n.primesLE, (1-(p:ℝ)⁻¹)⁻¹ := by
  let f := fun m : ℕ => (m:ℝ)⁻¹
  have geo {p : ℕ} (hp : p.Prime) : 0 ≤ (p:ℝ)⁻¹ ∧ (p:ℝ)⁻¹ < 1 := by
    have : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    exact ⟨by positivity,inv_lt_one_of_one_lt₀ this⟩
  have sums := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f:=f) (by simp [f]) (by intros; simp [f,mul_comm]) (fun {p} hp => by
      simpa [f, inv_pow, Real.norm_eq_abs, abs_of_nonneg] using
        summable_geometric_of_lt_one (geo hp).1 (geo hp).2) (n+1)
  let S := Icc 1 n
  let inc : {x // x ∈ S} ↪ (n+1).smoothNumbers :=
    ⟨fun i => ⟨i.val, Nat.mem_smoothNumbers_of_lt (mem_Icc.mp i.property).1
        (Nat.lt_succ_of_le (mem_Icc.mp i.property).2)⟩,
      fun i j h => Subtype.ext (congrArg (fun x : (n+1).smoothNumbers => (x:ℕ)) h)⟩
  let g := fun i : (n+1).smoothNumbers => f i
  have hs : ∑ i ∈ S.attach.map inc, g i ≤ ∑' i, g i :=
    sums.2.summable.sum_le_tsum _ (by intro i _; dsimp [f,g]; positivity)
  rw [sum_map] at hs
  change ∑ i ∈ S.attach, f (i:ℕ) ≤ _ at hs
  rw [sum_attach] at hs
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast]
  apply hs.trans_eq
  rw [sums.2.tsum_eq]
  apply Finset.prod_congr rfl
  intro p hp
  have h := geo (Nat.mem_primesLE.mp (show p ∈ n.primesLE from hp)).2
  simpa [f,inv_pow] using tsum_geometric_of_lt_one h.1 h.2

theorem log_log_le (n : ℕ) (hn : 2 ≤ n) :
    Real.log (Real.log n) ≤ 2*ShannonUpper.primeHarm n := by
  have hn1 : (1:ℝ)<n := by exact_mod_cast hn
  have hln := Real.log_pos hn1
  have bound : Real.log n ≤ (harmonic n:ℝ) := by
    apply le_trans _ (log_add_one_le_harmonic n)
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
  have H := Real.log_le_log hln (bound.trans (harmonic_le_product n))
  have primepos {p : ℕ} (hp : p ∈ n.primesLE) : 1 < (p:ℝ) := by
    exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
  rw [Real.log_prod (fun p hp => by
    have hx := inv_lt_one_of_one_lt₀ (primepos hp)
    positivity)] at H
  apply H.trans
  unfold ShannonUpper.primeHarm
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro p hp
  have hx := primepos hp
  have htwo : (2:ℝ)≤p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
  have hp0 : 0<(p:ℝ) := by linarith
  have h := inv_lt_one_of_one_lt₀ hx
  have hlog := Real.log_le_sub_one_of_pos (show 0<(1-(p:ℝ)⁻¹)⁻¹ by positivity)
  apply hlog.trans
  have Hpos : (0:ℝ)<p-1 := by linarith
  have hid : (1-(p:ℝ)⁻¹)⁻¹=(p:ℝ)/(p-1) := by field_simp
  rw [hid]
  field_simp [Hpos]; nlinarith
end
end ShannonSupply

namespace ShannonSupply
open Finset
noncomputable section
theorem largeH {x : ℕ} (t : ℕ) (ht : 4 ≤ t) (h : 2^(2^t) ≤ x) :
    ((t:ℝ)-3)/4 ≤ ShannonUpper.primeHarm x.sqrt := by
  let k := t-2
  let n : ℕ := 2^(2^k)
  have htk : t=k+2 := by dsimp [k]; omega
  have hn : n*n ≤ x := by
    dsimp [n]; rw [←pow_add]
    apply le_trans _ h
    apply Nat.pow_le_pow_right (by decide)
    rw [htk, pow_add]; simp; omega
  have hn2 : 2 ≤ n := by dsimp [n]; exact Nat.le_pow (by positivity)
  have hc := log_log_le n hn2
  have hl2 := Real.log_two_gt_d9
  have he : (n:ℝ) = 2^(2^k) := by dsimp [n]; norm_cast
  have hk1 : k-1+1=k := by omega
  have hlg : (2:ℝ)^(k-1) ≤ Real.log n := by
    rw [he,Real.log_pow]
    push_cast
    nth_rw 2 [←hk1]
    rw [pow_succ]
    nlinarith [show (0:ℝ)≤2^(k-1) by positivity]
  have he2 := Real.log_le_log (by positivity) hlg
  rw [Real.log_pow] at he2
  have hkc : ((k-1:ℕ):ℝ) = (t:ℝ)-3 := by
    have h' : (k-1)+3=t := by omega
    have hc : ((k-1:ℕ):ℝ) + 3 = (t:ℝ) := by exact_mod_cast h'
    linarith
  have hm : ShannonUpper.primeHarm n ≤ ShannonUpper.primeHarm x.sqrt := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hh,hp⟩ := Nat.mem_primesLE.mp hp
      exact Nat.mem_primesLE.mpr ⟨hh.trans (Nat.le_sqrt.mpr hn),hp⟩
    · intros; positivity
  rw [hkc] at he2
  have ht' : (4:ℝ)≤t := by exact_mod_cast ht
  nlinarith

theorem smallH {m t : ℕ} (c : ℕ) (hb : m < 2^(t+1)) (ht : 131072*(c+1)≤t) :
    ShannonUpper.primeHarm (m^c) ≤ (t:ℝ)/16 := by
  have hi : Nat.log 2 (m^c) ≤ c*(t+1) := by
    by_cases hm : m=0
    · subst m; cases c <;> simp
    have H := Nat.log_mono_right (b:=2) (Nat.pow_le_pow_left hb.le c)
    rw [← pow_mul, Nat.log_pow (by decide)] at H
    simpa [mul_comm] using H
  let y : ℝ := Nat.log 2 (m^c)
  have hy : 0≤y := by dsimp [y]; positivity
  have hy1 : y ≤ (c:ℝ)*((t:ℝ)+1) := by dsimp [y]; exact_mod_cast hi
  have hl : Real.log y ≤ 2*Real.sqrt y := by
    have hl0 := Real.log_le_rpow_div hy (show (0:ℝ)<1/2 by norm_num)
    rwa [← Real.sqrt_eq_rpow, div_div_eq_mul_div,div_one,mul_comm] at hl0
  have ht' : 131072*((c:ℝ)+1)≤t := by exact_mod_cast ht
  have hs := Real.sq_sqrt hy
  have hsq : Real.sqrt y ≤ (t:ℝ)/256 := by
    have hc : (c:ℝ)≥0 := by positivity
    have ht1 : (t:ℝ)≥1 := by linarith
    have h2 := mul_le_mul_of_nonneg_right ht' (show (0:ℝ)≤t by positivity)
    nlinarith [mul_nonneg hc (sub_nonneg.mpr ht1),sq_nonneg (Real.sqrt y - (t:ℝ)/256)]
  have hh := ShannonUpper.primeHarm_le (m^c)
  change _ ≤ 4*(1+Real.log y) at hh
  linarith
end
end ShannonSupply

namespace ShannonSupply
open Finset
noncomputable section
theorem supply (c : ℕ) : ∃ C : ℕ, 0<C ∧ ∃ X : ℕ, ∀ x ≥ X,
    x * Nat.log 2 (Nat.log 2 x) ≤ C * ∑ p ∈ ((Nat.sqrt x).primesLE.filter
      (fun p => (Nat.log 2 x)^c < p)), x/p := by
  let T := 131072*(c+1)
  refine ⟨16,by decide,2^(2^T),?_⟩
  intro x hx
  let m := Nat.log 2 x
  let t := Nat.log 2 m
  have hm0 : 2^T ≤ m := Nat.le_log_of_pow_le (by decide) hx
  have ht0 : T ≤ t := Nat.le_log_of_pow_le (by decide) hm0
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hmp : 0 < m := lt_of_lt_of_le (by positivity) hm0
  have hT : 131072 * (c+1) ≤ t := ht0
  have ht : 16 ≤ t := by omega
  have bound : 2^(2^t) ≤ x := (Nat.pow_le_pow_right (by decide)
    (Nat.pow_log_le_self 2 hmp.ne')).trans (Nat.pow_log_le_self 2 hx0.ne')
  have top := largeH t (by omega) bound
  have bot := smallH c (Nat.lt_pow_succ_log_self (by decide) m) hT
  let S := x.sqrt.primesLE.filter fun p => m^c<p
  let G := x.sqrt.primesLE.filter fun p => ¬m^c<p
  let f := fun p : ℕ => (p:ℝ)⁻¹
  have split : (∑ p ∈ S, f p) + (∑ p ∈ G, f p) = ShannonUpper.primeHarm x.sqrt :=
    sum_filter_add_sum_filter_not _ _ _
  have hg : (∑ p ∈ G, f p) ≤ ShannonUpper.primeHarm (m^c) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hm,hl⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨by simpa using hl,(Nat.mem_primesLE.mp hm).2⟩
    · intros; dsimp [f]; positivity
  have htR : (16:ℝ)≤t := by exact_mod_cast ht
  have hh : (t:ℝ) ≤ 8*(∑ p ∈ S, f p) := by linarith
  have whole : (x:ℝ)*(∑ p ∈ S, f p) ≤ 2*∑ p ∈ S, (↑(x/p):ℝ) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp1,hp2⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    have hpx := hp1.trans (Nat.sqrt_le_self x)
    have hpq := Nat.div_pos hpx hp2.pos
    have hnear := (Nat.lt_mul_div_succ x hp2.pos).le
    have hnext : x/p+1 ≤ 2*(x/p) := by omega
    have H : x ≤ 2*(x/p)*p := hnear.trans (by simpa [mul_comm p] using Nat.mul_le_mul_left p hnext)
    have hpR : 0 < (p:ℝ) := by exact_mod_cast hp2.pos
    dsimp [f]; rw [←div_eq_mul_inv, div_le_iff₀ hpR]
    exact_mod_cast H
  have hfin : (x:ℝ) * t ≤ 16*∑ p ∈ S, (↑(x/p):ℝ) := by
    nlinarith [mul_nonneg (show (0:ℝ)≤x by positivity) (sub_nonneg.mpr hh)]
  exact_mod_cast hfin
end
end ShannonSupply


/-! The prime base of the rough almost-prime lower estimate for A356903.
The sole analytic prime-counting input is mathlib's elementary Chebyshev lower bound. -/
namespace ShannonEstimates
open Finset Filter
noncomputable section

private theorem polylog_small (c : ℕ) : ∃ X : ℕ, ∀ x ≥ X,
    8*(Nat.log 2 x)^(c+1) ≤ x := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) (c+1) (r:=2) (by norm_num)).bound
      (show (0:ℝ)<1/8 by norm_num))
  refine ⟨2^K, fun x hx => ?_⟩
  have hxpos : 0 < x := (by positivity : 0 < 2^K).trans_le hx
  have hk := Nat.le_log_of_pow_le (by decide : 1<2) hx
  have hh := hK (Nat.log 2 x) hk
  simp only [Real.norm_eq_abs, abs_pow, abs_of_nonneg (show (0:ℝ) ≤ (Nat.log 2 x:ℝ) by positivity), abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  have hh' : (8:ℝ)*(Nat.log 2 x : ℝ)^(c+1) ≤ 2^Nat.log 2 x := by linarith
  exact (show 8*(Nat.log 2 x)^(c+1) ≤ 2^Nat.log 2 x by exact_mod_cast hh').trans
    (Nat.pow_log_le_self 2 hxpos.ne')

private theorem prime_log_bound (x : ℕ) (hx : 2 ≤ x) :
    x ≤ (x.primeCounting+1)*(Nat.log 2 x+1) := by
  let k := Nat.log 2 x
  have hb : (x+1:ℝ) ≤ (2:ℝ)^(k+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (b:=2) (by decide) x
  have H := Real.log_le_log (show 0 < (x+1:ℝ) by positivity) hb
  rw [Real.log_pow] at H
  push_cast at H
  have hlog : Real.log x ≤ ((k:ℝ)+1)*Real.log 2 := by
    exact (Real.log_le_log (by exact_mod_cast (by omega : 0<x)) (by linarith : (x:ℝ)≤x+1)).trans H
  have hp := (div_le_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1<x)))).mp (Chebyshev.pi_ge x)
  have mulBound := mul_le_mul_of_nonneg_left hlog (show 0≤(x.primeCounting:ℝ) by positivity)
  have total : (x:ℝ)*Real.log 2 ≤ (((x.primeCounting:ℝ)+1)*((k:ℝ)+1))*Real.log 2 := by nlinarith
  exact_mod_cast (mul_le_mul_iff_of_pos_right (show (0:ℝ)<Real.log 2 by positivity)).mp total

private theorem all_primes (x z : ℕ) :
    x.primeCounting ≤ z + (roughAt 2 z x).card := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have hsub : x.primesLE ⊆ (Icc 1 z) ∪ roughAt 2 z x := by
    intro p hp
    obtain ⟨hp',hp⟩ := Nat.mem_primesLE.mp hp
    by_cases hz : p ≤ z
    · exact mem_union_left _ (mem_Icc.mpr ⟨hp.one_le,hz⟩)
    · apply mem_union_right
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le,hp'⟩,by simp [hp.divisors, hp.ne_one.symm],
        by simpa [hp.primeFactors] using (lt_of_not_ge hz)⟩
  have := (card_le_card hsub).trans (card_union_le _ _)
  simpa using this

theorem rough_prime_base (c : ℕ) : ∃ C : ℕ, 0<C ∧ ∃ X, ∀ x ≥ X,
    x ≤ C * (roughAt 2 ((Nat.log 2 x)^c) x).card * Nat.log 2 x := by
  obtain ⟨X,hX⟩ := polylog_small c
  refine ⟨4,by decide,max X 2,fun x hx => ?_⟩
  let k := Nat.log 2 x
  let r := (roughAt 2 (k^c) x).card
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  have hk : 1 ≤ k := Nat.log_pos (by decide) hx2
  have hkpow : 1 ≤ k^c := Nat.one_le_pow _ _ hk
  have lower := prime_log_bound x hx2
  have hπ := all_primes x (k^c)
  change x.primeCounting ≤ k^c + r at hπ
  change x ≤ (x.primeCounting+1)*(k+1) at lower
  have hsm := hX x ((le_max_left _ _).trans hx)
  change 8*k^(c+1) ≤ x at hsm
  rw [pow_succ] at hsm
  have : x ≤ (k^c+r+1)*(2*k) := lower.trans (Nat.mul_le_mul (by omega) (by omega))
  change x ≤ 4*r*k
  nlinarith [Nat.mul_le_mul_right k hkpow]

theorem quotient_logs (c : ℕ) : ∃ X : ℕ, ∀ x ≥ X, ∀ p : ℕ, 0<p → p ≤ x.sqrt →
    (Nat.log 2 x)^c ≤ (Nat.log 2 (x/p))^(c+1) ∧
    Nat.log 2 (Nat.log 2 x) ≤ 2*Nat.log 2 (Nat.log 2 (x/p)) := by
  let M := max (3^c) 4
  refine ⟨(2^M)*(2^M),fun x hx p hp hp' => ?_⟩
  let y := x/p
  have hxy : x.sqrt ≤ y := (Nat.le_div_iff_mul_le hp).mpr
    ((Nat.mul_le_mul_left x.sqrt hp').trans (Nat.sqrt_le x))
  have hyM : 2^M ≤ y := (Nat.le_sqrt.mpr hx).trans hxy
  let k := Nat.log 2 y
  have hM : M ≤ k := Nat.le_log_of_pow_le (by decide) hyM
  have hk : 4 ≤ k := (le_max_right _ _).trans hM
  have hc : 3^c ≤ k := (le_max_left _ _).trans hM
  have hxlt := Nat.sqrt_lt.mp (show x.sqrt < y+1 by omega)
  have hylt : y+1 ≤ 2^(k+1) := Nat.lt_pow_succ_log_self (b:=2) (by decide) y
  have hep : x < 2^(2*(k+1)) := by
    calc
      x < (y+1)*(y+1) := hxlt
      _ ≤ (2^(k+1))*(2^(k+1)) := Nat.mul_le_mul hylt hylt
      _ = _ := by rw [← pow_add, two_mul]
  have hkx : Nat.log 2 x < 2*(k+1) := Nat.log_lt_of_lt_pow (Nat.sqrt_pos.mp (hp.trans_le hp')).ne' hep
  constructor
  · calc
      _ ≤ (3*k)^c := Nat.pow_le_pow_left (by omega) _
      _ = 3^c*k^c := mul_pow _ _ _
      _ ≤ k*k^c := Nat.mul_le_mul_right _ hc
      _ = _ := by rw [pow_succ]; ring
  · have H := Nat.log_mono_right (b:=2) (show Nat.log 2 x ≤ (k*2)*2 by omega)
    rw [Nat.log_mul_base (by decide) (by omega), Nat.log_mul_base (by decide) (by omega)] at H
    have hlog : 2 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) hk
    change Nat.log 2 (Nat.log 2 x) ≤ 2*Nat.log 2 k
    omega
end
end ShannonEstimates

private theorem normalized_permutation : Set.BijOn FactorWindow.a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  apply Shannon.of_sparse
  apply ShannonEstimates.sparse_multiples
    (fun p s t hp hs ht hps hpt => Shannon.spacing hp hs ht hps hpt)
  apply ShannonEstimates.rare_of_counts ShannonUpper.H1
  apply ShannonEstimates.uniform_from_rough
  apply ShannonEstimates.finish_lower
  exact ShannonEstimates.lower_induction ShannonEstimates.rough_prime_base
    ShannonEstimates.quotient_logs ShannonSupply.supply



theorem OMA.solution : type_of% @OMA.S_oeis_a356850.main := by
  apply normalized_permutation.congr
  intro n hn
  change 1 ≤ n at hn
  simp [FactorWindow.a, OMA.S_oeis_a356850.a, FactorWindow.terms, show n ≠ 0 by omega]
