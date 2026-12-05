import OMAStatements.S_oeis_a353917
import Mathlib

namespace OMA.A353917Proof

open OMA.S_oeis_a353917

/-! ### Step 0: Radical and squarefree helpers -/

def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

lemma rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma rad_ne_zero (n : ℕ) : rad n ≠ 0 := (rad_pos n).ne'

lemma primeFactors_rad (n : ℕ) : (rad n).primeFactors = n.primeFactors :=
  Nat.primeFactors_prod_primeFactors n

lemma rad_dvd (n : ℕ) : rad n ∣ n :=
  Nat.prod_primeFactors_dvd n

lemma rad_eq_self_of_squarefree {n : ℕ} (hn : Squarefree n) : rad n = n :=
  Nat.prod_primeFactors_of_squarefree hn

lemma squarefree_prod_primes : ∀ {s : Finset ℕ}, (∀ p ∈ s, p.Prime) → Squarefree (∏ p ∈ s, p) := by
  intro s
  induction s using Finset.induction with
  | empty =>
    intro _
    simp
  | @insert a s ha ih =>
    intro hs
    rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
    have hap : a.Prime := hs a (Finset.mem_insert_self a s)
    refine ⟨?_, hap.squarefree, ih fun q hq => hs q (Finset.mem_insert_of_mem hq)⟩
    refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
    exact (Nat.coprime_primes hap (hs q (Finset.mem_insert_of_mem hq))).mpr fun h => ha (h ▸ hq)

lemma squarefree_rad (n : ℕ) : Squarefree (rad n) :=
  squarefree_prod_primes fun _ hp => Nat.prime_of_mem_primeFactors hp

lemma dvd_of_squarefree_of_primeFactors_subset {j k : ℕ} (hj : Squarefree j) (hk : k ≠ 0)
    (hsub : j.primeFactors ⊆ k.primeFactors) : j ∣ k := by
  rw [← rad_eq_self_of_squarefree hj]
  exact (Nat.prod_primeFactors_dvd_iff hk).mpr hsub

lemma primeFactors_nonempty_of_two_le {n : ℕ} (hn : 2 ≤ n) : n.primeFactors.Nonempty := by
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩⟩

lemma two_le_card_primeFactors_of_squarefree_composite {j : ℕ} (hj2 : 2 ≤ j) (hnp : ¬ j.Prime)
    (hsq : Squarefree j) : 2 ≤ j.primeFactors.card := by
  by_contra hlt
  push Not at hlt
  have hne : j.primeFactors.Nonempty := primeFactors_nonempty_of_two_le hj2
  have hcard1 : j.primeFactors.card = 1 := by
    have := hne.card_pos
    omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard1
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hp]; simp)
  have hj_eq : j = p := by
    rw [← rad_eq_self_of_squarefree hsq, rad, hp, Finset.prod_singleton]
  exact hnp (hj_eq ▸ hp_prime)

lemma exists_prime_pow_of_card_primeFactors_eq_one {u : ℕ} (hu2 : 2 ≤ u) (hnp : ¬ u.Prime)
    (hcard : u.primeFactors.card = 1) : ∃ p r, p.Prime ∧ 2 ≤ r ∧ u = p ^ r := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hp]; simp)
  have hu_eq : u = p ^ u.factorization p := by
    have h := Nat.prod_primeFactors_pow_factorization (by omega : u ≠ 0)
    rw [hp, Finset.prod_singleton] at h
    exact h
  refine ⟨p, u.factorization p, hp_prime, ?_, hu_eq⟩
  by_contra hlt
  push Not at hlt
  interval_cases u.factorization p
  · rw [pow_zero] at hu_eq; omega
  · rw [pow_one] at hu_eq; exact hnp (hu_eq ▸ hp_prime)

/-! ### Step 1: Characterization of `Cond` -/

lemma one_lt_gcd_of_subset {a b : ℕ} (ha : 2 ≤ a) (_hb : b ≠ 0)
    (hsub : a.primeFactors ⊆ b.primeFactors) : 1 < Nat.gcd a b := by
  obtain ⟨p, hp⟩ := primeFactors_nonempty_of_two_le ha
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp
  have hpb : p ∣ b := Nat.dvd_of_mem_primeFactors (hsub hp)
  have hpgcd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
  have hgcd_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (by omega)
  have hple : p ≤ Nat.gcd a b := Nat.le_of_dvd hgcd_pos hpgcd
  have := hp_prime.two_le
  omega

lemma cond_symm {j k : ℕ} (h : Cond j k) : Cond k j := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨?_, ?_, ?_, h5, h4⟩
  · rwa [Nat.gcd_comm]
  · rw [min_comm, Nat.gcd_comm]; exact h2
  · rw [max_comm, Nat.gcd_comm]; exact h3

lemma cond_ne_zero {j k : ℕ} (hj : 2 ≤ j) (h : Cond j k) : k ≠ 0 := by
  intro hk0
  subst hk0
  have h2 := h.2.1
  simp only [Nat.gcd_zero_right, Nat.primeFactors_zero, Finset.card_empty, min_zero] at h2
  have hpos := (primeFactors_nonempty_of_two_le hj).card_pos
  omega

lemma cond_two_le {j k : ℕ} (hj : 2 ≤ j) (h : Cond j k) : 2 ≤ k := by
  have hk0 : k ≠ 0 := cond_ne_zero hj h
  have hk1 : k ≠ 1 := by
    intro hk1
    subst hk1
    have := h.1
    simp at this
  omega

lemma cond_not_prime {j k : ℕ} (h : Cond j k) : ¬ k.Prime := by
  intro hk
  have hgcd_ne1 : Nat.gcd j k ≠ 1 := by have := h.1; omega
  have hgcd_eq : Nat.gcd j k = k := ((hk.dvd_iff_eq hgcd_ne1).mp (Nat.gcd_dvd_right j k)).symm
  exact h.2.2.2.2 (hgcd_eq ▸ Nat.gcd_dvd_left j k)

lemma cond_composite {j k : ℕ} (hj : 2 ≤ j) (h : Cond j k) : 2 ≤ k ∧ ¬ k.Prime :=
  ⟨cond_two_le hj h, cond_not_prime h⟩

lemma cond_iff_ssubset {j k : ℕ} (hj : j ≠ 0) (hk : k ≠ 0) :
    Cond j k ↔
      1 < Nat.gcd j k ∧
      (j.primeFactors ⊂ k.primeFactors ∨ k.primeFactors ⊂ j.primeFactors) ∧
      ¬ j ∣ k ∧ ¬ k ∣ j := by
  unfold Cond
  rw [Nat.primeFactors_gcd hj hk]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, ?_, h4, h5⟩
    rcases le_total j.primeFactors.card k.primeFactors.card with hle | hle
    · left
      rw [min_eq_left hle] at h2
      rw [max_eq_right hle] at h3
      have hinter : j.primeFactors ∩ k.primeFactors = j.primeFactors :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hsub : j.primeFactors ⊆ k.primeFactors := Finset.inter_eq_left.mp hinter
      rw [hinter] at h3
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by rw [heq] at h3; omega⟩
    · right
      rw [min_eq_right hle] at h2
      rw [max_eq_left hle] at h3
      have hinter : j.primeFactors ∩ k.primeFactors = k.primeFactors :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have hsub : k.primeFactors ⊆ j.primeFactors := Finset.inter_eq_right.mp hinter
      rw [hinter] at h3
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by rw [heq] at h3; omega⟩
  · rintro ⟨h1, hss | hss, h4, h5⟩
    · have hinter : j.primeFactors ∩ k.primeFactors = j.primeFactors :=
        Finset.inter_eq_left.mpr hss.subset
      have hlt : j.primeFactors.card < k.primeFactors.card := Finset.card_lt_card hss
      rw [hinter]
      exact ⟨h1, by omega, by omega, h4, h5⟩
    · have hinter : j.primeFactors ∩ k.primeFactors = k.primeFactors :=
        Finset.inter_eq_right.mpr hss.subset
      have hlt : k.primeFactors.card < j.primeFactors.card := Finset.card_lt_card hss
      rw [hinter]
      exact ⟨h1, by omega, by omega, h4, h5⟩

lemma not_squarefree_of_cond_ssubset {j k : ℕ} (hk : k ≠ 0) (hcond : Cond j k)
    (hss : j.primeFactors ⊂ k.primeFactors) : ¬ Squarefree j := fun hsq =>
  hcond.2.2.2.1 (dvd_of_squarefree_of_primeFactors_subset hsq hk hss.subset)

/-! ### Step 2: Nonemptiness of candidates for `nextTerm` -/

lemma not_mem_of_foldr_max_lt : ∀ {l : List ℕ} {x : ℕ}, l.foldr max 0 < x → x ∉ l
  | [], _, _ => by simp
  | a :: t, x, hx => by
    simp only [List.foldr_cons, max_lt_iff] at hx
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, not_mem_of_foldr_max_lt hx.2⟩

lemma exists_next_cand {j : ℕ} (hj2 : 2 ≤ j) (hnp : ¬ j.Prime) (l : List ℕ) :
    ({k : ℕ | k ∉ l ∧ Cond j k}).Nonempty := by
  let M := l.foldr max 0
  by_cases hsq : Squarefree j
  · have hcard : 2 ≤ j.primeFactors.card :=
      two_le_card_primeFactors_of_squarefree_composite hj2 hnp hsq
    obtain ⟨p, hp⟩ := primeFactors_nonempty_of_two_le hj2
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    let r := M + 2
    have hr2 : 2 ≤ r := by omega
    have hpr_gt : M < p ^ r := by
      have h1 : M < 2 ^ r := lt_trans (by omega : M < r) Nat.lt_two_pow_self
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_left hp_prime.two_le r)
    have hpr_ne : p ^ r ≠ 0 := pow_ne_zero r hp_prime.ne_zero
    have hpr_two : 2 ≤ p ^ r := le_trans hp_prime.two_le (Nat.le_self_pow (by omega) p)
    have hpf : (p ^ r).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp_prime
    have hsub : (p ^ r).primeFactors ⊆ j.primeFactors := by
      rw [hpf]; exact Finset.singleton_subset_iff.mpr hp
    have hss : (p ^ r).primeFactors ⊂ j.primeFactors :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by
        rw [← heq, hpf, Finset.card_singleton] at hcard; omega⟩
    have hndvd1 : ¬ j ∣ p ^ r := by
      intro hdvd
      have hle := Finset.card_le_card (Nat.primeFactors_mono hdvd hpr_ne)
      rw [hpf, Finset.card_singleton] at hle
      omega
    have hndvd2 : ¬ p ^ r ∣ j := by
      intro hdvd
      have hp2 : p * p ∣ j := by
        rw [← sq]
        exact dvd_trans (Nat.pow_dvd_pow p hr2) hdvd
      exact hp_prime.not_isUnit (hsq p hp2)
    have hgcd : 1 < Nat.gcd j (p ^ r) := by
      rw [Nat.gcd_comm]
      exact one_lt_gcd_of_subset hpr_two (by omega) hsub
    refine ⟨p ^ r, not_mem_of_foldr_max_lt hpr_gt, ?_⟩
    exact (cond_iff_ssubset (by omega) hpr_ne).mpr ⟨hgcd, Or.inr hss, hndvd1, hndvd2⟩
  · obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max j M + 1)
    let k := rad j * q
    have hk_gt : M < k := by
      have hrad1 : 1 ≤ rad j := rad_pos j
      have hqM : M < q := by omega
      calc M < q := hqM
        _ = 1 * q := (one_mul q).symm
        _ ≤ rad j * q := Nat.mul_le_mul_right q hrad1
    have hq_not_mem : q ∉ j.primeFactors := by
      intro hmem
      have hle : q ≤ j := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hmem)
      omega
    have hq_ndvd_rad : ¬ q ∣ rad j := by
      intro hdvd
      have : q ∈ (rad j).primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hdvd, rad_ne_zero j⟩
      rw [primeFactors_rad] at this
      exact hq_not_mem this
    have hcop : (rad j).Coprime q := (hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_rad).symm
    have hsq_k : Squarefree k :=
      Nat.squarefree_mul_iff.mpr ⟨hcop, squarefree_rad j, hq_prime.squarefree⟩
    have hk_ne : k ≠ 0 := mul_ne_zero (rad_ne_zero j) hq_prime.ne_zero
    have hpf : k.primeFactors = j.primeFactors ∪ {q} := by
      rw [Nat.primeFactors_mul (rad_ne_zero j) hq_prime.ne_zero, primeFactors_rad,
        hq_prime.primeFactors]
    have hsub : j.primeFactors ⊆ k.primeFactors := by
      rw [hpf]; exact Finset.subset_union_left
    have hss : j.primeFactors ⊂ k.primeFactors :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by
        have : q ∈ k.primeFactors := by rw [hpf]; simp
        rw [← heq] at this
        exact hq_not_mem this⟩
    have hndvd1 : ¬ j ∣ k := fun hdvd => hsq (hsq_k.squarefree_of_dvd hdvd)
    have hndvd2 : ¬ k ∣ j := fun hdvd =>
      hq_not_mem (Nat.mem_primeFactors.mpr ⟨hq_prime, dvd_trans (dvd_mul_left q (rad j)) hdvd, by omega⟩)
    have hgcd : 1 < Nat.gcd j k := one_lt_gcd_of_subset hj2 hk_ne hsub
    refine ⟨k, not_mem_of_foldr_max_lt hk_gt, ?_⟩
    exact (cond_iff_ssubset (by omega) hk_ne).mpr ⟨hgcd, Or.inl hss, hndvd1, hndvd2⟩

/-! ### Step 3: Properties of `L` and `a` -/

lemma a_succ_eq_headD (n : ℕ) : a (n + 1) = (L n).headD 0 := rfl

lemma a_add_two_eq (n : ℕ) : a (n + 2) = nextTerm (a (n + 1)) (L n) := rfl

lemma L_spec (n : ℕ) :
    (∀ x ∈ L n, 2 ≤ x ∧ ¬ x.Prime) ∧ (L n).Nodup ∧ (2 ≤ (L n).headD 0 ∧ ¬ ((L n).headD 0).Prime) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [L, List.mem_singleton] at hx
      subst hx
      exact ⟨by omega, by decide⟩
    · simp [L]
    · simp only [L, List.headD_cons]
      exact ⟨by omega, by decide⟩
  | succ n ih =>
    rcases ih with ⟨hall, hnodup, hj2, hjnp⟩
    have hne := exists_next_cand hj2 hjnp (L n)
    have hmem : nextTerm ((L n).headD 0) (L n) ∉ L n ∧
        Cond ((L n).headD 0) (nextTerm ((L n).headD 0) (L n)) :=
      Nat.sInf_mem hne
    have hcomp := cond_composite hj2 hmem.2
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [L, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hcomp
      · exact hall x hx
    · exact List.nodup_cons.mpr ⟨hmem.1, hnodup⟩
    · simpa only [L, List.headD_cons] using hcomp

lemma a_composite {n : ℕ} (hn : 1 ≤ n) : 2 ≤ a n ∧ ¬ (a n).Prime := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (L_spec m).2.2

lemma a_succ_spec {n : ℕ} (hn : 1 ≤ n) : a (n + 1) ∉ L (n - 1) ∧ Cond (a n) (a (n + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcomp := (L_spec m).2.2
  have hne := exists_next_cand hcomp.1 hcomp.2 (L m)
  exact Nat.sInf_mem hne

lemma a_succ_le {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm_not : m ∉ L (n - 1)) (hm_cond : Cond (a n) m) :
    a (n + 1) ≤ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact Nat.sInf_le ⟨hm_not, hm_cond⟩

lemma mem_L_iff (n x : ℕ) : x ∈ L n ↔ ∃ i, 1 ≤ i ∧ i ≤ n + 1 ∧ a i = x := by
  induction n with
  | zero =>
    simp only [L, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨1, le_rfl, le_rfl, rfl⟩
    · rintro ⟨i, hi1, hi2, rfl⟩
      have hi : i = 1 := by omega
      subst hi
      rfl
  | succ n ih =>
    simp only [L, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi1, hi2, rfl⟩)
      · exact ⟨n + 2, by omega, le_rfl, rfl⟩
      · exact ⟨i, hi1, by omega, rfl⟩
    · rintro ⟨i, hi1, hi2, rfl⟩
      by_cases h : i = n + 2
      · left; subst h; rfl
      · right; exact ⟨i, hi1, by omega, rfl⟩

lemma a_injOn : Set.InjOn a (Set.Ici 1) := by
  have hlt_false : ∀ {i j : ℕ}, 1 ≤ i → i < j → a i = a j → False := by
    intro i j hi hlt hij
    have hnot := (a_succ_spec (n := j - 1) (by omega)).1
    have hsub : j - 1 + 1 = j := by omega
    rw [hsub, ← hij] at hnot
    have hmem : a i ∈ L (j - 1 - 1) := (mem_L_iff (j - 1 - 1) (a i)).mpr ⟨i, hi, by omega, rfl⟩
    exact hnot hmem
  intro i hi j hj hij
  simp only [Set.mem_Ici] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hlt_false hi hlt hij
  · exact hlt_false hj hlt hij.symm

/-! ### Step 4: Value set `V` and Greedy Lemma -/

def V : Set ℕ := a '' Set.Ici 1

lemma mem_V_of_mem_L {n x : ℕ} (hx : x ∈ L n) : x ∈ V := by
  obtain ⟨i, hi1, _, rfl⟩ := (mem_L_iff n x).mp hx
  exact ⟨i, hi1, rfl⟩

lemma greedy_finite {u : ℕ} (hu : u ∉ V) : {n : ℕ | 1 ≤ n ∧ Cond (a n) u}.Finite := by
  let S : Set ℕ := {n : ℕ | 1 ≤ n ∧ Cond (a n) u}
  have himg_sub : (fun n => a (n + 1)) '' S ⊆ Set.Iic u := by
    rintro _ ⟨n, ⟨hn1, hcond⟩, rfl⟩
    have hnot : u ∉ L (n - 1) := fun hmem => hu (mem_V_of_mem_L hmem)
    exact a_succ_le hn1 hnot hcond
  have hinj : Set.InjOn (fun n => a (n + 1)) S := by
    intro n₁ _ n₂ _ h
    have := a_injOn (show 1 ≤ n₁ + 1 by omega) (show 1 ≤ n₂ + 1 by omega) h
    omega
  exact Set.Finite.of_finite_image ((Set.finite_Iic u).subset himg_sub) hinj

lemma mem_V_of_infinite_cond {u : ℕ} (hinf : {m ∈ V | Cond m u}.Infinite) : u ∈ V := by
  by_contra hu
  have hfin : {n : ℕ | 1 ≤ n ∧ Cond (a n) u}.Finite := greedy_finite hu
  have hsub : {m ∈ V | Cond m u} ⊆ a '' {n : ℕ | 1 ≤ n ∧ Cond (a n) u} := by
    rintro m ⟨⟨n, hn1, rfl⟩, hcond⟩
    exact ⟨n, ⟨hn1, hcond⟩, rfl⟩
  exact hinf ((hfin.image a).subset hsub)

/-! ### Step 5 & 6: Lemma A and Lemma B -/

lemma prime_pow_inf_implies_mul_mem {p : ℕ} (hp : p.Prime)
    (hinf : {r : ℕ | 2 ≤ r ∧ p ^ r ∈ V}.Infinite)
    {u : ℕ} (hpu : p ∣ u) (hu_card : 2 ≤ u.primeFactors.card) : u ∈ V := by
  have hu0 : u ≠ 0 := by
    intro h0; subst h0; simp at hu_card
  let R : Set ℕ := {r : ℕ | 2 ≤ r ∧ p ^ r ∈ V} \ Set.Iic (u.factorization p)
  have hR_inf : R.Infinite := hinf.sdiff (Set.finite_Iic _)
  have hM_inf : ((fun r => p ^ r) '' R).Infinite :=
    hR_inf.image (Nat.pow_right_injective hp.two_le).injOn
  apply mem_V_of_infinite_cond
  refine hM_inf.mono ?_
  rintro _ ⟨r, ⟨⟨hr2, hprV⟩, hr_gt⟩, rfl⟩
  simp only [Set.mem_Iic, not_le] at hr_gt
  have hpr_ne : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
  have hpr_two : 2 ≤ p ^ r := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hpf : (p ^ r).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
  have hp_mem : p ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpu, hu0⟩
  have hsub : (p ^ r).primeFactors ⊆ u.primeFactors := by
    rw [hpf]; exact Finset.singleton_subset_iff.mpr hp_mem
  have hss : (p ^ r).primeFactors ⊂ u.primeFactors :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by
      rw [← heq, hpf, Finset.card_singleton] at hu_card; omega⟩
  have hndvd1 : ¬ p ^ r ∣ u := by
    rw [hp.pow_dvd_iff_le_factorization hu0]
    omega
  have hndvd2 : ¬ u ∣ p ^ r := by
    intro hdvd
    have hle := Finset.card_le_card (Nat.primeFactors_mono hdvd hpr_ne)
    rw [hpf, Finset.card_singleton] at hle
    omega
  have hgcd : 1 < Nat.gcd (p ^ r) u := one_lt_gcd_of_subset hpr_two hu0 hsub
  exact ⟨hprV, (cond_iff_ssubset hpr_ne hu0).mpr ⟨hgcd, Or.inl hss, hndvd1, hndvd2⟩⟩

lemma mul_v1_inf_implies_all_prime_pows {p : ℕ} (hp : p.Prime)
    (hinf : {m ∈ V | p ∣ m ∧ 2 ≤ m.primeFactors.card ∧ ¬ p ^ 2 ∣ m}.Infinite)
    {r : ℕ} (hr : 2 ≤ r) : p ^ r ∈ V := by
  apply mem_V_of_infinite_cond
  refine hinf.mono ?_
  rintro m ⟨hmV, hpm, hm_card, hnp2⟩
  have hm0 : m ≠ 0 := by
    intro h0; subst h0; simp at hm_card
  have hpr_ne : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
  have hpr_two : 2 ≤ p ^ r := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hpf : (p ^ r).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
  have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm0⟩
  have hsub : (p ^ r).primeFactors ⊆ m.primeFactors := by
    rw [hpf]; exact Finset.singleton_subset_iff.mpr hp_mem
  have hss : (p ^ r).primeFactors ⊂ m.primeFactors :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by
      rw [← heq, hpf, Finset.card_singleton] at hm_card; omega⟩
  have hndvd1 : ¬ m ∣ p ^ r := by
    intro hdvd
    have hle := Finset.card_le_card (Nat.primeFactors_mono hdvd hpr_ne)
    rw [hpf, Finset.card_singleton] at hle
    omega
  have hndvd2 : ¬ p ^ r ∣ m := fun hdvd => hnp2 (dvd_trans (Nat.pow_dvd_pow p hr) hdvd)
  have hgcd : 1 < Nat.gcd m (p ^ r) := by
    rw [Nat.gcd_comm]
    exact one_lt_gcd_of_subset hpr_two hm0 hsub
  exact ⟨hmV, (cond_iff_ssubset hm0 hpr_ne).mpr ⟨hgcd, Or.inr hss, hndvd1, hndvd2⟩⟩

/-! ### Step 7: Lemma C (`one_prime_pow_inf_implies_surj`) -/

lemma one_prime_pow_inf_implies_surj {p : ℕ} (hp : p.Prime)
    (hinf : {r : ℕ | 2 ≤ r ∧ p ^ r ∈ V}.Infinite) :
    ∀ u, 2 ≤ u → ¬ u.Prime → u ∈ V := by
  have h_all_pows : ∀ q, q.Prime → ∀ r, 2 ≤ r → q ^ r ∈ V := by
    intro q hq r hr
    by_cases hqp : q = p
    · subst hqp
      let P : Set ℕ := {q' : ℕ | q'.Prime ∧ q' ≠ q}
      have hP_inf : P.Infinite := by
        apply Set.infinite_of_not_bddAbove
        rintro ⟨B, hB⟩
        obtain ⟨q', hq'_ge, hq'_prime⟩ := Nat.exists_infinite_primes (max B q + 1)
        have hle := hB (show q' ∈ P from ⟨hq'_prime, by omega⟩)
        omega
      have hS_inf : ((fun q' => q * q') '' P).Infinite :=
        hP_inf.image (mul_right_injective₀ hq.ne_zero).injOn
      refine mul_v1_inf_implies_all_prime_pows hq ?_ hr
      refine hS_inf.mono ?_
      rintro _ ⟨q', ⟨hq'_prime, hq'_ne⟩, rfl⟩
      have hpf : (q * q').primeFactors = {q, q'} := by
        rw [Nat.primeFactors_mul hq.ne_zero hq'_prime.ne_zero, hq.primeFactors, hq'_prime.primeFactors]
        ext x; simp
      have hcard : 2 ≤ (q * q').primeFactors.card := by
        rw [hpf, Finset.card_pair hq'_ne.symm]
      have hmemV : q * q' ∈ V :=
        prime_pow_inf_implies_mul_mem hq hinf (dvd_mul_right q q') hcard
      have hnp2 : ¬ q ^ 2 ∣ q * q' := by
        intro hdvd
        rw [sq] at hdvd
        have hqq' : q ∣ q' := Nat.dvd_of_mul_dvd_mul_left hq.pos hdvd
        exact hq'_ne ((hq'_prime.dvd_iff_eq hq.ne_one).mp hqq')
      exact ⟨hmemV, dvd_mul_right q q', hcard, hnp2⟩
    · have hS_inf : ((fun k => p ^ k * q) '' Set.Ici 1).Infinite := by
        refine (Set.Ici_infinite 1).image ?_
        intro k₁ _ k₂ _ heq
        have hpk : p ^ k₁ = p ^ k₂ := mul_right_cancel₀ hq.ne_zero heq
        exact Nat.pow_right_injective hp.two_le hpk
      refine mul_v1_inf_implies_all_prime_pows hq ?_ hr
      refine hS_inf.mono ?_
      rintro _ ⟨k, hk1, rfl⟩
      simp only [Set.mem_Ici] at hk1
      have hpf : (p ^ k * q).primeFactors = {p, q} := by
        rw [Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) hq.ne_zero,
          Nat.primeFactors_prime_pow (by omega) hp, hq.primeFactors]
        ext x; simp
      have hcard : 2 ≤ (p ^ k * q).primeFactors.card := by
        rw [hpf, Finset.card_pair (Ne.symm hqp)]
      have hpdvd : p ∣ p ^ k * q := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) q
      have hmemV : p ^ k * q ∈ V := prime_pow_inf_implies_mul_mem hp hinf hpdvd hcard
      have hnq2 : ¬ q ^ 2 ∣ p ^ k * q := by
        intro hdvd
        rw [sq] at hdvd
        have hqpk : q ∣ p ^ k := Nat.dvd_of_mul_dvd_mul_right hq.pos hdvd
        have hqp_dvd : q ∣ p := hq.dvd_of_dvd_pow hqpk
        exact hqp ((hp.dvd_iff_eq hq.ne_one).mp hqp_dvd).symm
      exact ⟨hmemV, dvd_mul_left q (p ^ k), hcard, hnq2⟩
  intro u hu2 hunp
  by_cases hcard : u.primeFactors.card = 1
  · obtain ⟨q, r, hq, hr2, rfl⟩ := exists_prime_pow_of_card_primeFactors_eq_one hu2 hunp hcard
    exact h_all_pows q hq r hr2
  · have hpos : 0 < u.primeFactors.card := (primeFactors_nonempty_of_two_le hu2).card_pos
    have hcard2 : 2 ≤ u.primeFactors.card := by omega
    obtain ⟨q, hq_mem⟩ := primeFactors_nonempty_of_two_le hu2
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hqu : q ∣ u := Nat.dvd_of_mem_primeFactors hq_mem
    have hq_inf : {r : ℕ | 2 ≤ r ∧ q ^ r ∈ V}.Infinite := by
      refine (Set.Ici_infinite 2).mono ?_
      intro r hr
      exact ⟨hr, h_all_pows q hq_prime r hr⟩
    exact prime_pow_inf_implies_mul_mem hq_prime hq_inf hqu hcard2

/-! ### Step 8: Existence of a prime with infinitely many powers in `V` -/

noncomputable def q0 (n : ℕ) : ℕ := sInf {q : ℕ | q.Prime ∧ ¬ q ∣ a n}

noncomputable def kTerm (n : ℕ) : ℕ := rad (a n) * q0 n

lemma exists_prime_pow_inf : ∃ p, p.Prime ∧ {r : ℕ | 2 ≤ r ∧ p ^ r ∈ V}.Infinite := by
  let I : Set ℕ := {n : ℕ | 1 ≤ n ∧ (a n).primeFactors ⊂ (a (n + 1)).primeFactors}
  have hI_inf : I.Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    let N := B + 1
    have hnotI : ∀ n, N ≤ n → n ∉ I := by
      intro n hn hnI
      have := hB hnI
      omega
    have hdec : ∀ t, (a (N + t)).primeFactors.card + t ≤ (a N).primeFactors.card := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have h1 : 1 ≤ N + t := by omega
        have hcond := (a_succ_spec h1).2
        have hne1 : a (N + t) ≠ 0 := by have := (a_composite h1).1; omega
        have hne2 : a (N + t + 1) ≠ 0 := by have := (a_composite (by omega : 1 ≤ N + t + 1)).1; omega
        have hss_or := ((cond_iff_ssubset hne1 hne2).mp hcond).2.1
        have hss : (a (N + t + 1)).primeFactors ⊂ (a (N + t)).primeFactors := by
          rcases hss_or with h | h
          · exact False.elim (hnotI (N + t) (by omega) ⟨h1, h⟩)
          · exact h
        have hlt := Finset.card_lt_card hss
        rw [show N + (t + 1) = N + t + 1 by omega]
        omega
    have hcontra := hdec ((a N).primeFactors.card + 1)
    omega
  -- Properties of `kTerm n` for `n ∈ I`
  have hk_props : ∀ n ∈ I,
      kTerm n ∈ V ∧ 2 ∣ kTerm n ∧ 2 ≤ (kTerm n).primeFactors.card ∧ ¬ 2 ^ 2 ∣ kTerm n ∧
      ¬ Squarefree (a n) ∧ rad (a n) ≤ kTerm n := by
    intro n hnI
    rcases hnI with ⟨hn1, hss⟩
    have han2 : 2 ≤ a n := (a_composite hn1).1
    have han1_2 : 2 ≤ a (n + 1) := (a_composite (by omega)).1
    have hcond_step : Cond (a n) (a (n + 1)) := (a_succ_spec hn1).2
    have hnsq : ¬ Squarefree (a n) := not_squarefree_of_cond_ssubset (by omega) hcond_step hss
    have hq_nonempty : ({q : ℕ | q.Prime ∧ ¬ q ∣ a n}).Nonempty := by
      obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (a n + 1)
      refine ⟨q, hq_prime, fun hdvd => ?_⟩
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hq0_spec : (q0 n).Prime ∧ ¬ q0 n ∣ a n := Nat.sInf_mem hq_nonempty
    have hq0_not_mem : q0 n ∉ (a n).primeFactors := fun hmem =>
      hq0_spec.2 (Nat.dvd_of_mem_primeFactors hmem)
    have hq0_ndvd_rad : ¬ q0 n ∣ rad (a n) := fun hdvd =>
      hq0_spec.2 (dvd_trans hdvd (rad_dvd (a n)))
    have hcop : (rad (a n)).Coprime (q0 n) :=
      (hq0_spec.1.coprime_iff_not_dvd.mpr hq0_ndvd_rad).symm
    have hsq_k : Squarefree (kTerm n) :=
      Nat.squarefree_mul_iff.mpr ⟨hcop, squarefree_rad (a n), hq0_spec.1.squarefree⟩
    have hk_ne : kTerm n ≠ 0 := mul_ne_zero (rad_ne_zero (a n)) hq0_spec.1.ne_zero
    have h2_dvd_k : 2 ∣ kTerm n := by
      by_cases h2a : 2 ∣ a n
      · have h2_mem : 2 ∈ (rad (a n)).primeFactors := by
          rw [primeFactors_rad]
          exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2a, by omega⟩
        exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors h2_mem) (q0 n)
      · have hle : q0 n ≤ 2 := Nat.sInf_le ⟨Nat.prime_two, h2a⟩
        have hge : 2 ≤ q0 n := hq0_spec.1.two_le
        have hq0_eq : q0 n = 2 := by omega
        exact hq0_eq ▸ dvd_mul_left (q0 n) (rad (a n))
    have hnot4_dvd_k : ¬ 2 ^ 2 ∣ kTerm n := by
      intro hdvd
      rw [sq] at hdvd
      exact Nat.prime_two.not_isUnit (hsq_k 2 hdvd)
    have hpf_k : (kTerm n).primeFactors = (a n).primeFactors ∪ {q0 n} := by
      rw [kTerm, Nat.primeFactors_mul (rad_ne_zero (a n)) hq0_spec.1.ne_zero,
        primeFactors_rad, hq0_spec.1.primeFactors]
    have hsub_k : (a n).primeFactors ⊆ (kTerm n).primeFactors := by
      rw [hpf_k]; exact Finset.subset_union_left
    have hss_k : (a n).primeFactors ⊂ (kTerm n).primeFactors :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub_k, fun heq => by
        have : q0 n ∈ (kTerm n).primeFactors := by rw [hpf_k]; simp
        rw [← heq] at this
        exact hq0_not_mem this⟩
    have hcard_k : 2 ≤ (kTerm n).primeFactors.card := by
      have hpos := (primeFactors_nonempty_of_two_le han2).card_pos
      have hlt := Finset.card_lt_card hss_k
      omega
    have hcond_k : Cond (a n) (kTerm n) := by
      refine (cond_iff_ssubset (by omega) hk_ne).mpr ⟨one_lt_gcd_of_subset han2 hk_ne hsub_k,
        Or.inl hss_k, ?_, ?_⟩
      · exact fun hdvd => hnsq (hsq_k.squarefree_of_dvd hdvd)
      · exact fun hdvd => hq0_spec.2 (dvd_trans (dvd_mul_left (q0 n) (rad (a n))) hdvd)
    have hk_le : kTerm n ≤ a (n + 1) := by
      obtain ⟨r, hr_mem, hr_not⟩ := Finset.exists_of_ssubset hss
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
      have hr_dvd : r ∣ a (n + 1) := Nat.dvd_of_mem_primeFactors hr_mem
      have hr_ndvd : ¬ r ∣ a n := fun hdvd =>
        hr_not (Nat.mem_primeFactors.mpr ⟨hr_prime, hdvd, by omega⟩)
      have hq0_le_r : q0 n ≤ r := Nat.sInf_le ⟨hr_prime, hr_ndvd⟩
      have hrad_dvd : rad (a n) ∣ a (n + 1) :=
        (Nat.prod_primeFactors_dvd_iff (by omega)).mpr hss.subset
      have hcop_r : (rad (a n)).Coprime r :=
        (hr_prime.coprime_iff_not_dvd.mpr fun hdvd => hr_ndvd (dvd_trans hdvd (rad_dvd (a n)))).symm
      have hmul_dvd : rad (a n) * r ∣ a (n + 1) :=
        hcop_r.mul_dvd_of_dvd_of_dvd hrad_dvd hr_dvd
      have hmul_le : rad (a n) * r ≤ a (n + 1) := Nat.le_of_dvd (by omega) hmul_dvd
      exact le_trans (Nat.mul_le_mul_left (rad (a n)) hq0_le_r) hmul_le
    have hk_mem_V : kTerm n ∈ V := by
      by_cases hmemL : kTerm n ∈ L (n - 1)
      · exact mem_V_of_mem_L hmemL
      · have ha_le : a (n + 1) ≤ kTerm n := a_succ_le hn1 hmemL hcond_k
        have heq : kTerm n = a (n + 1) := le_antisymm hk_le ha_le
        exact ⟨n + 1, show 1 ≤ n + 1 by omega, heq.symm⟩
    have hrad_le_k : rad (a n) ≤ kTerm n :=
      Nat.le_mul_of_pos_right (rad (a n)) hq0_spec.1.pos
    exact ⟨hk_mem_V, h2_dvd_k, hcard_k, hnot4_dvd_k, hnsq, hrad_le_k⟩
  by_cases hkinf : (kTerm '' I).Infinite
  · refine ⟨2, Nat.prime_two, ?_⟩
    have hall2 : ∀ r, 2 ≤ r → 2 ^ r ∈ V := by
      intro r hr
      refine mul_v1_inf_implies_all_prime_pows Nat.prime_two ?_ hr
      refine hkinf.mono ?_
      rintro _ ⟨n, hnI, rfl⟩
      rcases hk_props n hnI with ⟨hV, h2, hcard, h4, _, _⟩
      exact ⟨hV, h2, hcard, h4⟩
    exact (Set.Ici_infinite 2).mono fun r hr => ⟨hr, hall2 r hr⟩
  · rw [Set.not_infinite] at hkinf
    obtain ⟨B, hB⟩ := hkinf.bddAbove
    have hrad_fin : ((fun n => rad (a n)) '' I).Finite := by
      refine (Set.finite_Iic B).subset ?_
      rintro _ ⟨n, hnI, rfl⟩
      exact le_trans (hk_props n hnI).2.2.2.2.2 (hB ⟨n, hnI, rfl⟩)
    have hex_fiber : ∃ R, {n ∈ I | rad (a n) = R}.Infinite := by
      by_contra hno
      push Not at hno
      have hI_eq : I ⊆ ⋃ R ∈ (fun n => rad (a n)) '' I, {n ∈ I | rad (a n) = R} := by
        intro n hnI
        exact Set.mem_biUnion ⟨n, hnI, rfl⟩ ⟨hnI, rfl⟩
      have hI_fin : I.Finite := (hrad_fin.biUnion fun R _ => hno R).subset hI_eq
      exact hI_inf hI_fin
    obtain ⟨R, hJ_inf⟩ := hex_fiber
    let J : Set ℕ := {n ∈ I | rad (a n) = R}
    obtain ⟨n₀, hn₀I, hR_eq⟩ := hJ_inf.nonempty
    have hsqR : Squarefree R := hR_eq ▸ squarefree_rad (a n₀)
    have hR_ne : R ≠ 0 := hR_eq ▸ rad_ne_zero (a n₀)
    have hR_pf : R.primeFactors = (a n₀).primeFactors := by
      rw [← hR_eq, primeFactors_rad]
    have hR_pf_ne : R.primeFactors.Nonempty := by
      rw [hR_pf]
      exact primeFactors_nonempty_of_two_le (a_composite hn₀I.1).1
    obtain ⟨p, hp_mem⟩ := hR_pf_ne
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd_R : p ∣ R := Nat.dvd_of_mem_primeFactors hp_mem
    have hRq_mem_V : ∀ q, q.Prime → q ∉ R.primeFactors → R * q ∈ V := by
      intro q hq hq_not
      have hq_ndvd_R : ¬ q ∣ R := fun hdvd =>
        hq_not (Nat.mem_primeFactors.mpr ⟨hq, hdvd, hR_ne⟩)
      have hcop : R.Coprime q := (hq.coprime_iff_not_dvd.mpr hq_ndvd_R).symm
      have hsqRq : Squarefree (R * q) :=
        Nat.squarefree_mul_iff.mpr ⟨hcop, hsqR, hq.squarefree⟩
      have hRq_ne : R * q ≠ 0 := mul_ne_zero hR_ne hq.ne_zero
      have hpf_Rq : (R * q).primeFactors = R.primeFactors ∪ {q} := by
        rw [Nat.primeFactors_mul hR_ne hq.ne_zero, hq.primeFactors]
      have hsub_Rq : R.primeFactors ⊆ (R * q).primeFactors := by
        rw [hpf_Rq]; exact Finset.subset_union_left
      have hss_Rq : R.primeFactors ⊂ (R * q).primeFactors :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub_Rq, fun heq => by
          have : q ∈ (R * q).primeFactors := by rw [hpf_Rq]; simp
          rw [← heq] at this
          exact hq_not this⟩
      have haJ_inf : (a '' J).Infinite :=
        hJ_inf.image (a_injOn.mono fun n hn => hn.1.1)
      apply mem_V_of_infinite_cond
      refine haJ_inf.mono ?_
      rintro _ ⟨n, ⟨hnI, hrad_n⟩, rfl⟩
      have han2 : 2 ≤ a n := (a_composite hnI.1).1
      have hpf_n : (a n).primeFactors = R.primeFactors := by
        rw [← hrad_n, primeFactors_rad]
      have hnsq_n : ¬ Squarefree (a n) := (hk_props n hnI).2.2.2.2.1
      have hndvd1 : ¬ a n ∣ R * q := fun hdvd => hnsq_n (hsqRq.squarefree_of_dvd hdvd)
      have hndvd2 : ¬ R * q ∣ a n := fun hdvd => by
        have hq_mem : q ∈ (a n).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hq, dvd_trans (dvd_mul_left q R) hdvd, by omega⟩
        rw [hpf_n] at hq_mem
        exact hq_not hq_mem
      have hsub_n : (a n).primeFactors ⊆ (R * q).primeFactors := by
        rw [hpf_n]; exact hsub_Rq
      have hss_n : (a n).primeFactors ⊂ (R * q).primeFactors := by
        rw [hpf_n]; exact hss_Rq
      refine ⟨⟨n, hnI.1, rfl⟩, (cond_iff_ssubset (by omega) hRq_ne).mpr
        ⟨one_lt_gcd_of_subset han2 hRq_ne hsub_n, Or.inl hss_n, hndvd1, hndvd2⟩⟩
    let Q : Set ℕ := {q : ℕ | q.Prime ∧ q ∉ R.primeFactors}
    have hQ_inf : Q.Infinite := by
      apply Set.infinite_of_not_bddAbove
      rintro ⟨C, hC⟩
      obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max C R + 1)
      have hq_not : q ∉ R.primeFactors := fun hmem => by
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hR_ne) (Nat.dvd_of_mem_primeFactors hmem)
        omega
      have hle := hC (show q ∈ Q from ⟨hq_prime, hq_not⟩)
      omega
    have hM_inf : ((fun q => R * q) '' Q).Infinite :=
      hQ_inf.image (mul_right_injective₀ hR_ne).injOn
    refine ⟨p, hp_prime, ?_⟩
    have hallp : ∀ r, 2 ≤ r → p ^ r ∈ V := by
      intro r hr
      refine mul_v1_inf_implies_all_prime_pows hp_prime ?_ hr
      refine hM_inf.mono ?_
      rintro _ ⟨q, ⟨hq_prime, hq_not⟩, rfl⟩
      have hq_ndvd_R : ¬ q ∣ R := fun hdvd =>
        hq_not (Nat.mem_primeFactors.mpr ⟨hq_prime, hdvd, hR_ne⟩)
      have hcop : R.Coprime q := (hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_R).symm
      have hsqRq : Squarefree (R * q) :=
        Nat.squarefree_mul_iff.mpr ⟨hcop, hsqR, hq_prime.squarefree⟩
      have hpf_Rq : (R * q).primeFactors = R.primeFactors ∪ {q} := by
        rw [Nat.primeFactors_mul hR_ne hq_prime.ne_zero, hq_prime.primeFactors]
      have hcard_Rq : 2 ≤ (R * q).primeFactors.card := by
        have hss : R.primeFactors ⊂ (R * q).primeFactors :=
          Finset.ssubset_iff_subset_ne.mpr ⟨by rw [hpf_Rq]; exact Finset.subset_union_left,
            fun heq => by
              have : q ∈ (R * q).primeFactors := by rw [hpf_Rq]; simp
              rw [← heq] at this; exact hq_not this⟩
        have hpos : 0 < R.primeFactors.card := Finset.card_pos.mpr ⟨p, hp_mem⟩
        have hlt := Finset.card_lt_card hss
        omega
      have hnp2 : ¬ p ^ 2 ∣ R * q := by
        intro hdvd
        rw [sq] at hdvd
        exact hp_prime.not_isUnit (hsqRq p hdvd)
      exact ⟨hRq_mem_V q hq_prime hq_not, dvd_mul_of_dvd_left hp_dvd_R q, hcard_Rq, hnp2⟩
    exact (Set.Ici_infinite 2).mono fun r hr => ⟨hr, hallp r hr⟩

theorem main_proof : Set.BijOn a (Set.Ici 1) {k : ℕ | 2 ≤ k ∧ ¬ k.Prime} := by
  refine ⟨fun n hn => a_composite hn, a_injOn, ?_⟩
  obtain ⟨p, hp, hinf⟩ := exists_prime_pow_inf
  intro u hu
  exact one_prime_pow_inf_implies_surj hp hinf u hu.1 hu.2

end OMA.A353917Proof

open OMA.A353917Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a353917.main := main_proof
